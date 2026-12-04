/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurPacketMultiplicity
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicEllipticTransfer

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Endoscopic Character Transfer, Shuffle Cosets, and Duality on Compact Unitary Groups

For $G = \mathrm{U}(n)$ ($n = n_1 + n_2$) and $H = \mathrm{U}(n_1) \times \mathrm{U}(n_2)
\hookrightarrow \mathrm{U}(n)$, the Shelstad–Rogawski–Labesse archimedean endoscopic character
transfer is governed by the $(n_1, n_2)$-shuffle coset representatives
$W^H \subset \mathfrak{S}_n$ for $W_H = \mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2}$.
Under standard Lean axioms, this module establishes:
1. Shuffle cosets $|W^H| = \binom{n_1 + n_2}{n_1}$, Coxeter signs
   $\mathrm{sgn}(\sigma) = (-1)^{\ell(\sigma)}$, and parabolic factorization
   $\mathfrak{S}_{n_1 + n_2} \simeq W^H \times (\mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2})$.
2. Weyl-numerator transfer/lift identities, infinitesimal character invariance, $L^2(H)$-norm²
   $= \binom{n_1 + n_2}{n_1}$, and singular-weight vanishing.
3. Contragredient duality $\chi_{d^*} = \overline{\chi_d}$, shuffle involution $w^\vee$ with sign
   $(-1)^{n_1 n_2} = \varepsilon_{n, n_1}^{n_1}$, and Arthur packet projection on $S_\psi$.
4. Explicit $\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$ and Rogawski's
   $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$ realizations plus sharpness
   counterexamples (Labesse 1999, §3.3; Labesse 2011, §§3–4; Rogawski 1990, Ch. 4–5; Shelstad 1982).
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Shuffle Cosets, Parabolic Factorization, and Coxeter Inversion Signs -/

section ShuffleCosetsAndSigns

private lemma perm_apply_inv_self_aux {α : Type*} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x := by
  change (τ * τ⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]
private lemma perm_inv_apply_self_aux {α : Type*} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x := by
  change (τ⁻¹ * τ) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]
private lemma castAdd_ne_natAdd {n₁ n₂ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := i.2; omega
private lemma unit_int_mul_self_complex (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Block-diagonal parabolic Weyl subgroup embedding
$\mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2} \hookrightarrow \mathfrak{S}_{n_1 + n_2}$. -/
def parabolicBlockPermHom (n₁ n₂ : ℕ) :
    Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) →* Equiv.Perm (Fin (n₁ + n₂)) where
  toFun p := finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin n₁) (Fin n₂) p)
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' p q := Equiv.ext fun k ↦ by
    change finSumFinEquiv (Equiv.sumCongr (p.1 * q.1) (p.2 * q.2) (finSumFinEquiv.symm k)) = _
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp] theorem parabolicBlockPermHom_castAdd {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (i : Fin n₁) :
    parabolicBlockPermHom n₁ n₂ (σ₁, σ₂) (Fin.castAdd n₂ i) = Fin.castAdd n₂ (σ₁ i) := by
  change finSumFinEquiv (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (Fin.castAdd n₂ i))) = _; simp

@[simp] theorem parabolicBlockPermHom_natAdd {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (j : Fin n₂) :
    parabolicBlockPermHom n₁ n₂ (σ₁, σ₂) (Fin.natAdd n₁ j) = Fin.natAdd n₁ (σ₂ j) := by
  change finSumFinEquiv (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (Fin.natAdd n₁ j))) = _; simp

theorem parabolicBlockPermHom_injective (n₁ n₂ : ℕ) :
    Function.Injective (parabolicBlockPermHom n₁ n₂) := by
  rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
  exact Prod.ext
    (Equiv.ext fun i ↦ Fin.castAdd_injective n₁ n₂ (by
      simpa using congrArg (fun p : Equiv.Perm (Fin (n₁ + n₂)) ↦ p (Fin.castAdd n₂ i)) h))
    (Equiv.ext fun j ↦ Fin.natAdd_injective n₂ n₁ (by
      simpa using congrArg (fun p : Equiv.Perm (Fin (n₁ + n₂)) ↦ p (Fin.natAdd n₁ j)) h))

@[simp] theorem sign_parabolicBlockPermHom {n₁ n₂ : ℕ}
    (p : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    Equiv.Perm.sign (parabolicBlockPermHom n₁ n₂ p) =
      Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by
  change Equiv.Perm.sign (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p.1 p.2)) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Canonical $(n_1, n_2)$-shuffle predicate $W^H \subset \mathfrak{S}_{n_1 + n_2}$. -/
@[expose]
def IsShufflePerm (n₁ n₂ : ℕ) (w : Equiv.Perm (Fin (n₁ + n₂))) : Prop :=
  StrictMono (fun i : Fin n₁ ↦ w (Fin.castAdd n₂ i)) ∧
    StrictMono (fun j : Fin n₂ ↦ w (Fin.natAdd n₁ j))

theorem isShufflePerm_one (n₁ n₂ : ℕ) : IsShufflePerm n₁ n₂ 1 :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ Nat.add_lt_add_left h n₁⟩

/-- Finite set $W^H \subseteq \mathfrak{S}_{n_1 + n_2}$ of all $(n_1, n_2)$-shuffle permutations. -/
def shufflePermFinset (n₁ n₂ : ℕ) : Finset (Equiv.Perm (Fin (n₁ + n₂))) := by
  classical exact Finset.univ.filter (fun w ↦ IsShufflePerm n₁ n₂ w)

theorem mem_shufflePermFinset {n₁ n₂ : ℕ} (w : Equiv.Perm (Fin (n₁ + n₂))) :
    w ∈ shufflePermFinset n₁ n₂ ↔ IsShufflePerm n₁ n₂ w := by classical simp [shufflePermFinset]

private lemma card_image_castAdd {n₁ n₂ : ℕ} (τ : Equiv.Perm (Fin (n₁ + n₂))) :
    (Finset.univ.image (fun i : Fin n₁ ↦ τ (Fin.castAdd n₂ i))).card = n₁ := by
  have hi : Function.Injective (fun i : Fin n₁ ↦ τ (Fin.castAdd n₂ i)) :=
    τ.injective.comp (Fin.castAdd_injective n₁ n₂)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

private lemma compl_image_castAdd_eq_image_natAdd {n₁ n₂ : ℕ} (τ : Equiv.Perm (Fin (n₁ + n₂))) :
    (Finset.univ.image (fun i : Fin n₁ ↦ τ (Fin.castAdd n₂ i)))ᶜ =
      Finset.univ.image (fun j : Fin n₂ ↦ τ (Fin.natAdd n₁ j)) := by
  ext x; simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  obtain ⟨k, rfl⟩ := τ.surjective x; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left]
    exact ⟨fun h ↦ False.elim (h i rfl),
      fun ⟨j, hj⟩ _ _ ↦ castAdd_ne_natAdd i j (τ.injective hj.symm)⟩
  · simp only [finSumFinEquiv_apply_right]
    exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ i hi ↦ castAdd_ne_natAdd i j (τ.injective hi)⟩

private def shuffleOfSubset {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) (hS : S.card = n₁) :
    { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w } := by
  have hSc : Sᶜ.card = n₂ := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  let e₁ := S.orderEmbOfFin hS; let e₂ := Sᶜ.orderEmbOfFin hSc
  let f : Fin (n₁ + n₂) → Fin (n₁ + n₂) := Fin.append e₁ e₂
  have hf : Function.Injective f := fun a b hab ↦ by
    obtain ⟨i₁ | j₁, rfl⟩ := finSumFinEquiv.surjective a <;>
      obtain ⟨i₂ | j₂, rfl⟩ := finSumFinEquiv.surjective b
    · exact congrArg (finSumFinEquiv ∘ Sum.inl) (e₁.injective (by simpa [f] using hab))
    · have h1 : e₁ i₁ = e₂ j₂ := by simpa [f] using hab
      exact False.elim ((Finset.mem_compl.mp (h1 ▸ Finset.orderEmbOfFin_mem Sᶜ hSc j₂))
        (Finset.orderEmbOfFin_mem S hS i₁))
    · have h1 : e₂ j₁ = e₁ i₂ := by simpa [f] using hab
      exact False.elim ((Finset.mem_compl.mp (h1.symm ▸ Finset.orderEmbOfFin_mem Sᶜ hSc j₁))
        (Finset.orderEmbOfFin_mem S hS i₂))
    · exact congrArg (finSumFinEquiv ∘ Sum.inr) (e₂.injective (by simpa [f] using hab))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun _ _ h ↦ by change f _ < f _; simpa [f] using e₁.strictMono h,
    fun _ _ h ↦ by change f _ < f _; simpa [f] using e₂.strictMono h⟩

/-- Bijection between $(n_1, n_2)$-shuffles $W^H$ and $n_1$-element subsets of `Fin (n₁ + n₂)`. -/
def shufflePermEquivPowersetCard (n₁ n₂ : ℕ) :
    { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w } ≃
      Finset.powersetCard n₁ (Finset.univ : Finset (Fin (n₁ + n₂))) where
  toFun w := ⟨Finset.univ.image (fun i : Fin n₁ ↦ w.1 (Fin.castAdd n₂ i)),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_image_castAdd w.1⟩⟩
  invFun S := shuffleOfSubset S.1 (Finset.mem_powersetCard.mp S.2).2
  left_inv w := Subtype.ext <| Equiv.ext fun k ↦ by
    let S := Finset.univ.image (fun i : Fin n₁ ↦ w.1 (Fin.castAdd n₂ i))
    have hS : S.card = n₁ := card_image_castAdd w.1
    have hSc : Sᶜ.card = n₂ := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · change Fin.append (S.orderEmbOfFin hS) _ (Fin.castAdd n₂ i) = w.1 (Fin.castAdd n₂ i)
      rw [Fin.append_left]; exact (congrFun (Finset.orderEmbOfFin_unique hS
        (fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) w.2.1) i).symm
    · change Fin.append _ (Sᶜ.orderEmbOfFin hSc) (Fin.natAdd n₁ j) = w.1 (Fin.natAdd n₁ j)
      rw [Fin.append_right]; exact (congrFun (Finset.orderEmbOfFin_unique hSc (fun r ↦ by
        rw [compl_image_castAdd_eq_image_natAdd]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ r)) w.2.2) j).symm
  right_inv S := Subtype.ext <| by
    have hS : S.1.card = n₁ := (Finset.mem_powersetCard.mp S.2).2
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    simp_rw [show ∀ i : Fin n₁, (shuffleOfSubset S.1 hS).1 (Fin.castAdd n₂ i) =
      S.1.orderEmbOfFin hS i from fun i ↦ by
        change Fin.append (S.1.orderEmbOfFin hS) _ (Fin.castAdd n₂ i) = _; rw [Fin.append_left]]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S.1 hS i, fun hx ↦
      Set.mem_range.mp ((Finset.range_orderEmbOfFin S.1 hS).symm ▸ Finset.mem_coe.mpr hx)⟩

/-- Cardinality of $W^H \subseteq \mathfrak{S}_{n_1 + n_2}$ equals $\binom{n_1 + n_2}{n_1}$. -/
@[simp] theorem card_shufflePermFinset (n₁ n₂ : ℕ) :
    (shufflePermFinset n₁ n₂).card = Nat.choose (n₁ + n₂) n₁ := by
  classical
  let e : { w // w ∈ shufflePermFinset n₁ n₂ } ≃ { w // IsShufflePerm n₁ n₂ w } :=
    ⟨fun w ↦ ⟨w.1, (mem_shufflePermFinset w.1).mp w.2⟩,
     fun w ↦ ⟨w.1, (mem_shufflePermFinset w.1).mpr w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_congr
    (shufflePermEquivPowersetCard n₁ n₂), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Coxeter inversion length $\ell(\sigma) = |\{(a, b) : a < b \land \sigma(b) < \sigma(a)\}|$. -/
@[expose] def permInversionCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card

private def orderPairFin {n : ℕ} (a b : Fin n) : Fin n × Fin n := if a < b then (a, b) else (b, a)
private lemma orderPairFin_lt {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (orderPairFin a b).1 < (orderPairFin a b).2 := by
  unfold orderPairFin
  split_ifs with h
  · exact h
  · exact (lt_or_gt_of_ne hab).resolve_left h
private lemma orderPairFin_perm_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p.1 < p.2) :
    orderPairFin (σ.symm (orderPairFin (σ p.1) (σ p.2)).1)
      (σ.symm (orderPairFin (σ p.1) (σ p.2)).2) = p := by
  rcases p with ⟨i, j⟩; dsimp only at hp; unfold orderPairFin; split_ifs <;> simp_all [lt_asymm hp]

/-- **Coxeter Sign–Inversion Formula**: $\mathrm{sgn}(\sigma) = (-1)^{\ell(\sigma)}$. -/
theorem sign_eq_neg_one_pow_permInversionCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ permInversionCount σ := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let P : Equiv.Perm (Fin n) → ℤ := fun τ ↦ ∏ p ∈ U, ((τ p.2 : ℤ) - (τ p.1 : ℤ))
  have hdet : ∀ τ : Equiv.Perm (Fin n),
      (Matrix.vandermonde (fun k : Fin n ↦ ((τ k).1 : ℤ))).det = P τ := fun τ ↦ by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    exact Finset.prod_bij (fun q _ ↦ (q.1, q.2)) (fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2⟩)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hP_sign : P σ = ((Equiv.Perm.sign σ : ℤ)) * P 1 := by
    rw [← hdet σ, ← hdet 1, show Matrix.vandermonde (fun k : Fin n ↦ ((σ k).1 : ℤ)) =
      (Matrix.vandermonde (fun k : Fin n ↦ (k.1 : ℤ))).submatrix σ id from rfl,
      Matrix.det_permute, Int.cast_id]; rfl
  have hP_inv : P σ = (-1 : ℤ) ^ permInversionCount σ * P 1 := by
    have hsplit : P σ = ∏ p ∈ U, (if σ p.2 < σ p.1 then (-1 : ℤ) else 1) *
        (((orderPairFin (σ p.1) (σ p.2)).2 : ℤ) - ((orderPairFin (σ p.1) (σ p.2)).1 : ℤ)) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (Finset.mem_filter.mp hp).2.ne
        unfold orderPairFin; by_cases hlt : σ p.1 < σ p.2
        · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, one_mul]
        · rw [ite_eq_left ((lt_or_gt_of_ne hne).resolve_left hlt), ite_eq_right hlt]; ring
    rw [hsplit, Finset.prod_mul_distrib, show (∏ p ∈ U, if σ p.2 < σ p.1 then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ permInversionCount σ by
      rw [← Finset.prod_filter]; simp [permInversionCount, U, Finset.filter_filter]]
    congr 1; exact Finset.prod_bij (fun p _ ↦ orderPairFin (σ p.1) (σ p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        orderPairFin_lt (σ.injective.ne (Finset.mem_filter.mp hp).2.ne)⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have hi := congrArg (fun r : Fin n × Fin n ↦ orderPairFin (σ.symm r.1) (σ.symm r.2)) h
        rwa [orderPairFin_perm_inv σ (Finset.mem_filter.mp hp₁).2,
          orderPairFin_perm_inv σ (Finset.mem_filter.mp hp₂).2] at hi)
      (fun q hq ↦ ⟨orderPairFin (σ.symm q.1) (σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        orderPairFin_lt (σ.symm.injective.ne (Finset.mem_filter.mp hq).2.ne)⟩,
        orderPairFin_perm_inv σ.symm (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ rfl)
  have hP1 : P 1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    have : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
    change ((p.2.1 : ℤ) - (p.1.1 : ℤ)) ≠ 0; omega
  exact Units.ext <| by
    simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ hP1 (hP_sign.symm.trans hP_inv)

/-- Sign of `Fin.revPerm` equals $(-1)^{\binom{n}{2}}$. -/
theorem sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ Nat.choose n 2 := by
  rw [sign_eq_neg_one_pow_permInversionCount]; congr 1; unfold permInversionCount
  rw [show (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) from by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        and_iff_left_iff_imp]; exact fun h ↦ Fin.rev_lt_rev.mpr h,
    Finset.card_filter, Fintype.sum_prod_type_right,
    show (∑ j : Fin n, ∑ i : Fin n, if i < j then 1 else 0) = ∑ j : Fin n, j.1 from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.card_filter, show Finset.univ.filter (fun i : Fin n ↦ i < j) =
          Finset.Iio j from by ext; simp, Fin.card_Iio],
    Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]

private def extractBlockPerm {n₁ n₂ : ℕ} (u : Equiv.Perm (Fin (n₁ + n₂)))
    (h1 : ∀ i : Fin n₁, (u (Fin.castAdd n₂ i)).1 < n₁)
    (h2 : ∀ j : Fin n₂, n₁ ≤ (u (Fin.natAdd n₁ j)).1) :
    Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) :=
  let f₁ : Fin n₁ → Fin n₁ := fun i ↦ ⟨(u (Fin.castAdd n₂ i)).1, h1 i⟩
  let f₂ : Fin n₂ → Fin n₂ := fun j ↦
    ⟨(u (Fin.natAdd n₁ j)).1 - n₁, by have := (u (Fin.natAdd n₁ j)).2; have := h2 j; omega⟩
  (Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp fun a b hab ↦
      Fin.castAdd_injective n₁ n₂ (u.injective (Fin.ext (by
        simpa [f₁] using congrArg Fin.val hab)))),
   Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp fun a b hab ↦ by
      have hv := congrArg Fin.val hab; dsimp only [f₂] at hv; have := h2 a; have := h2 b
      exact Fin.natAdd_injective n₂ n₁ (u.injective (Fin.ext (by omega)))))

private lemma parabolicBlockPermHom_extractBlockPerm {n₁ n₂ : ℕ} (u : Equiv.Perm (Fin (n₁ + n₂)))
    (h1 : ∀ i : Fin n₁, (u (Fin.castAdd n₂ i)).1 < n₁)
    (h2 : ∀ j : Fin n₂, n₁ ≤ (u (Fin.natAdd n₁ j)).1) :
    parabolicBlockPermHom n₁ n₂ (extractBlockPerm u h1 h2) = u :=
  Equiv.ext fun k ↦ by
    dsimp only [extractBlockPerm]; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [finSumFinEquiv_apply_left, parabolicBlockPermHom_castAdd]; exact Fin.ext rfl
    · simp only [finSumFinEquiv_apply_right, parabolicBlockPermHom_natAdd]
      apply Fin.ext; have := h2 j
      change n₁ + ((u (Fin.natAdd n₁ j)).1 - n₁) = (u (Fin.natAdd n₁ j)).1; omega

/-- **Unique Parabolic Coset Factorization**:
$\mathfrak{S}_{n_1 + n_2} \simeq W^H \times (\mathfrak{S}_{n_1} \times \mathfrak{S}_{n_2})$. -/
def parabolicCosetEquiv (n₁ n₂ : ℕ) :
    Equiv.Perm (Fin (n₁ + n₂)) ≃
      { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w } ×
        (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) where
  toFun τ :=
    let S := Finset.univ.image (fun i : Fin n₁ ↦ τ (Fin.castAdd n₂ i))
    let hS : S.card = n₁ := card_image_castAdd τ
    let w := shuffleOfSubset S hS; let u := w.1⁻¹ * τ
    have hu1 : ∀ i : Fin n₁, (u (Fin.castAdd n₂ i)).1 < n₁ := fun i ↦ by
      obtain ⟨r, hr⟩ : τ (Fin.castAdd n₂ i) ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hwr : w.1 (Fin.castAdd n₂ r) = τ (Fin.castAdd n₂ i) := by
        change Fin.append (S.orderEmbOfFin hS) _ (Fin.castAdd n₂ r) = _; rwa [Fin.append_left]
      rw [show u (Fin.castAdd n₂ i) = Fin.castAdd n₂ r from by
        change w.1⁻¹ (τ (Fin.castAdd n₂ i)) = _; rw [← hwr, perm_inv_apply_self_aux]]; exact r.2
    have hu2 : ∀ j : Fin n₂, n₁ ≤ (u (Fin.natAdd n₁ j)).1 := fun j ↦ by
      have hSc : Sᶜ.card = n₂ := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
      obtain ⟨r, hr⟩ : τ (Fin.natAdd n₁ j) ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
        rw [Finset.range_orderEmbOfFin, compl_image_castAdd_eq_image_natAdd]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hwr : w.1 (Fin.natAdd n₁ r) = τ (Fin.natAdd n₁ j) := by
        change Fin.append _ (Sᶜ.orderEmbOfFin hSc) (Fin.natAdd n₁ r) = _; rwa [Fin.append_right]
      rw [show u (Fin.natAdd n₁ j) = Fin.natAdd n₁ r from by
        change w.1⁻¹ (τ (Fin.natAdd n₁ j)) = _; rw [← hwr, perm_inv_apply_self_aux]]; simp
    (w, extractBlockPerm u hu1 hu2)
  invFun p := p.1.1 * parabolicBlockPermHom n₁ n₂ p.2
  left_inv τ := by dsimp only; rw [parabolicBlockPermHom_extractBlockPerm, mul_inv_cancel_left]
  right_inv := fun ⟨w, σ₁, σ₂⟩ ↦ by
    have himg : Finset.univ.image
        (fun i : Fin n₁ ↦ (w.1 * parabolicBlockPermHom n₁ n₂ (σ₁, σ₂)) (Fin.castAdd n₂ i)) =
        Finset.univ.image (fun i : Fin n₁ ↦ w.1 (Fin.castAdd n₂ i)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        parabolicBlockPermHom_castAdd]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ₁ i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ₁⁻¹ i, by rw [perm_apply_inv_self_aux]; exact hi⟩⟩
    have hw_eq : shuffleOfSubset (Finset.univ.image
        (fun i : Fin n₁ ↦ (w.1 * parabolicBlockPermHom n₁ n₂ (σ₁, σ₂)) (Fin.castAdd n₂ i)))
        (card_image_castAdd _) = w := by
      have h1 := (shufflePermEquivPowersetCard n₁ n₂).left_inv w
      change shuffleOfSubset (Finset.univ.image (fun i : Fin n₁ ↦ w.1 (Fin.castAdd n₂ i)))
        (card_image_castAdd w.1) = w at h1; simpa only [himg] using h1
    refine Prod.ext hw_eq (parabolicBlockPermHom_injective n₁ n₂ ?_)
    rw [parabolicBlockPermHom_extractBlockPerm]
    change (shuffleOfSubset _ _).1⁻¹ * (w.1 * parabolicBlockPermHom n₁ n₂ (σ₁, σ₂)) = _
    rw [hw_eq, inv_mul_cancel_left]

theorem parabolicCosetEquiv_symm_apply {n₁ n₂ : ℕ}
    (w : { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w })
    (σ : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) :
    (parabolicCosetEquiv n₁ n₂).symm (w, σ) = w.1 * parabolicBlockPermHom n₁ n₂ σ := by
  unfold parabolicCosetEquiv; rfl

theorem parabolicCosetEquiv_mul_eq {n₁ n₂ : ℕ} (τ : Equiv.Perm (Fin (n₁ + n₂))) :
    (parabolicCosetEquiv n₁ n₂ τ).1.1 *
      parabolicBlockPermHom n₁ n₂ (parabolicCosetEquiv n₁ n₂ τ).2 = τ :=
  (parabolicCosetEquiv n₁ n₂).left_inv τ

theorem sign_parabolicCosetEquiv {n₁ n₂ : ℕ} (τ : Equiv.Perm (Fin (n₁ + n₂))) :
    Equiv.Perm.sign τ = Equiv.Perm.sign (parabolicCosetEquiv n₁ n₂ τ).1.1 *
      Equiv.Perm.sign (parabolicCosetEquiv n₁ n₂ τ).2.1 *
      Equiv.Perm.sign (parabolicCosetEquiv n₁ n₂ τ).2.2 := by
  conv_lhs => rw [← parabolicCosetEquiv_mul_eq τ]
  rw [map_mul, sign_parabolicBlockPermHom, mul_assoc]

theorem existsUnique_parabolicCosetFactorization {n₁ n₂ : ℕ} (τ : Equiv.Perm (Fin (n₁ + n₂))) :
    ∃! p : { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w } ×
      (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)), τ = p.1.1 * parabolicBlockPermHom n₁ n₂ p.2 :=
  ⟨parabolicCosetEquiv n₁ n₂ τ, (parabolicCosetEquiv_mul_eq τ).symm, fun p hp ↦
    (parabolicCosetEquiv n₁ n₂).symm.injective ((parabolicCosetEquiv_symm_apply p.1 p.2).trans
      (hp.symm.trans (parabolicCosetEquiv_mul_eq τ).symm))⟩

end ShuffleCosetsAndSigns

/-! ### 2. Endoscopic Character Transfer, Weyl-Numerator Identity, and $L^2$-Orthogonality -/

section EndoscopicCharacterTransferAndLift

private lemma continuous_finset_sum_aux {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_finset_prod_aux {X M ι : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x from
      funext fun _ ↦ Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (show Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ
    from by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        obtain ⟨hts, hti⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        have ha := hf a (Finset.mem_insert_self a t)
        rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
          funext fun _ ↦ Finset.sum_insert hat]
        exact ⟨ha.add hts, by rw [MeasureTheory.integral_add ha hts, hti, Finset.sum_insert hat]⟩).2

private lemma regular_angle_perturbation_exists {n : ℕ} (θ : Fin n → ℝ) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((m : ℝ) + 1) ∧
      compactWeylNumerator (compactWeylShift n) (fun k ↦ θ k + ε * (k.1 : ℝ)) ≠ 0 := by
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  have hbad : ∀ p ∈ P, ({ε : ℝ | ε ∈ Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)) ∧
      Complex.exp (Complex.I * ((θ p.1 + ε * (p.1.1 : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ p.2 + ε * (p.2.1 : ℝ) : ℝ) : ℂ))}).Finite := fun p hp ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    let a : ℝ := (θ p.1 - θ p.2) / (2 * Real.pi)
    let b : ℝ := ((p.2.1 : ℝ) - (p.1.1 : ℝ)) / (2 * Real.pi)
    have hb : 0 < b := div_pos (by
      have : (p.1.1 : ℝ) < (p.2.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      linarith) h2pi
    refine ((Finset.Icc (Int.floor (a - b / ((m : ℝ) + 1))) (Int.ceil a)).image
      (fun k : ℤ ↦ (a - (k : ℝ)) / b)).finite_toSet.subset fun ε ⟨⟨hε0, hε1⟩, hexp⟩ ↦ ?_
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      one_mul, zero_add, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      show (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi by simp,
      show (2 * (Real.pi : ℂ) * Complex.I).re = 0 by simp, mul_zero, add_zero] at him
    have hdiv : a - ε * b = (k : ℝ) := mul_right_cancel₀ h2pi.ne' <| by
      dsimp only [a, b]; rw [sub_mul, div_mul_cancel₀ _ h2pi.ne', mul_assoc,
        div_mul_cancel₀ _ h2pi.ne']; linarith
    have hk_ge : Int.floor (a - b / ((m : ℝ) + 1)) ≤ k := Int.floor_le_iff.mpr <| by
      have : ε * b < (1 / ((m : ℝ) + 1)) * b := mul_lt_mul_of_pos_right hε1 hb
      have : (1 / ((m : ℝ) + 1)) * b = b / ((m : ℝ) + 1) := by ring
      linarith
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, Int.le_ceil_iff.mpr (by nlinarith)⟩, by
        rw [show a - (k : ℝ) = ε * b by linarith, mul_div_cancel_right₀ _ hb.ne']⟩)
  obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := ((Set.Ioo_infinite
    (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).sdiff (P.finite_toSet.biUnion hbad)).nonempty
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦
    hnot (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), Finset.mem_Ioi.mp hj⟩)
      ⟨⟨hε0, hε1⟩, heq⟩)

private lemma eq_of_continuous_eq_on_weylReg {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hreg : ∀ θ : Fin n → ℝ, compactWeylNumerator (compactWeylShift n) θ ≠ 0 → f θ = g θ)
    (θ : Fin n → ℝ) : f θ = g θ := by
  choose ε hε0 hε1 hnz using regular_angle_perturbation_exists θ
  have hu : Filter.Tendsto (fun m k ↦ θ k + ε m * (k.1 : ℝ)) Filter.atTop (nhds θ) :=
    tendsto_pi_nhds.mpr fun k ↦ by
      have hε := squeeze_zero (fun m ↦ (hε0 m).le) (fun m ↦ (hε1 m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (hε.mul tendsto_const_nhds)
  have hft := (hf.tendsto θ).comp hu
  rw [show (f ∘ fun m k ↦ θ k + ε m * (k.1 : ℝ)) = g ∘ fun m k ↦ θ k + ε m * (k.1 : ℝ) from
    funext fun m ↦ hreg _ (hnz m)] at hft
  exact tendsto_nhds_unique hft ((hg.tendsto θ).comp hu)

private lemma eq_of_continuous_eq_on_weylReg_prod {n₁ n₂ : ℕ}
    {f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hreg : ∀ θ₁ θ₂, compactWeylNumerator (compactWeylShift n₁) θ₁ ≠ 0 →
      compactWeylNumerator (compactWeylShift n₂) θ₂ ≠ 0 → f θ₁ θ₂ = g θ₁ θ₂)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : f θ₁ θ₂ = g θ₁ θ₂ :=
  eq_of_continuous_eq_on_weylReg (hf.comp (continuous_id.prodMk continuous_const))
    (hg.comp (continuous_id.prodMk continuous_const)) (fun θ₁' h1 ↦
      eq_of_continuous_eq_on_weylReg (hf.comp (continuous_const.prodMk continuous_id))
        (hg.comp (continuous_const.prodMk continuous_id)) (fun θ₂' h2 ↦ hreg θ₁' θ₂' h1 h2) θ₂) θ₁

private lemma eq_and_perm_eq_of_strictAnti_comp_eq_aux {n : ℕ} {μ₁ μ₂ : Fin n → ℤ}
    (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hcomp : μ₁ ∘ σ₁ = μ₂ ∘ σ₂) : μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k, μ₁ (τ k) = μ₂ k := fun k ↦ by
    have hk := congrFun hcomp (σ₂⁻¹ k); dsimp only [Function.comp_apply] at hk
    rwa [perm_apply_inv_self_aux] at hk
  have hτ1 : τ = 1 := Equiv.ext fun i ↦ congrFun ((Finset.orderEmbOfFin_unique
    (s := (Finset.univ : Finset (Fin n))) (Fintype.card_fin n) (fun _ ↦ Finset.mem_univ _)
      (fun a b hab ↦ by
        have hlt : μ₁ (τ b) < μ₁ (τ a) := by rw [hτ_eq a, hτ_eq b]; exact hμ₂ hab
        by_contra hnot; exact (not_le_of_gt hlt) (hμ₁.antitone (not_lt.mp hnot)))).trans
    (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
      (Fintype.card_fin n) (fun _ ↦ Finset.mem_univ _) strictMono_id).symm) i
  exact ⟨funext fun k ↦ by simpa only [hτ1, Equiv.Perm.one_apply] using hτ_eq k,
    mul_inv_eq_one.mp hτ1⟩

private lemma compactWeylShift_eq (n : ℕ) (k : Fin n) :
    compactWeylShift n k = (n : ℤ) - 1 - (k.1 : ℤ) := by
  have h := compactWeylShift_rev n (Fin.rev k); rw [Fin.rev_rev, Fin.val_rev] at h; omega

private lemma strictAnti_sub_compactWeylShift_antitone {n : ℕ} {μ : Fin n → ℤ}
    (hμ : StrictAnti μ) : Antitone (fun k : Fin n ↦ μ k - compactWeylShift n k) := by
  have hstep : ∀ (d : ℕ) (i j : Fin n), j.1 = i.1 + d → μ j + (j.1 : ℤ) ≤ μ i + (i.1 : ℤ) := by
    intro d; induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega)]
    | succ d ih =>
      intro i j hij; let m : Fin n := ⟨i.1 + d, by have := j.2; omega⟩
      have := ih i m rfl; have : μ j < μ m := hμ (show m < j by change i.1 + d < j.1; omega)
      have : (m.1 : ℤ) = (i.1 : ℤ) + (d : ℤ) := by dsimp only [m]; push_cast; rfl
      omega
  intro i j hij; have := hstep (j.1 - i.1) i j (by have : i.1 ≤ j.1 := hij; omega)
  dsimp only; rw [compactWeylShift_eq, compactWeylShift_eq]; omega

/-- Holomorphic cross-Vandermonde transfer factor
$\Delta_{\mathrm{cross}}^{\mathrm{hol}}(\theta_1, \theta_2) =
\prod_{i, j} (e^{i \theta_{1, i}} - e^{i \theta_{2, j}})$. -/
@[expose] def endoscopicCrossVandermonde {n₁ n₂ : ℕ} (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂,
    (Complex.exp (Complex.I * (θ₁ i : ℂ)) - Complex.exp (Complex.I * (θ₂ j : ℂ)))

@[fun_prop] theorem continuous_endoscopicCrossVandermonde (n₁ n₂ : ℕ) :
    Continuous (Function.uncurry (endoscopicCrossVandermonde (n₁ := n₁) (n₂ := n₂))) :=
  continuous_finset_prod_aux Finset.univ fun i _ ↦
    continuous_finset_prod_aux Finset.univ fun j _ ↦
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)))).sub
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))))

/-- **Block Factorization of the Compact Unitary Weyl Denominator**. -/
theorem compactWeylNumerator_shift_append {n₁ n₂ : ℕ} (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append θ₁ θ₂) =
      compactWeylNumerator (compactWeylShift n₁) θ₁ *
        compactWeylNumerator (compactWeylShift n₂) θ₂ *
        endoscopicCrossVandermonde θ₁ θ₂ := by
  let f (a b : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))
  have hIoi : ∀ {m : ℕ} (a : Fin m) (g : Fin m → ℂ),
      (∏ b ∈ Finset.Ioi a, g b) = ∏ b : Fin m, if a < b then g b else 1 := fun a g ↦ by
    rw [← Finset.prod_filter]; congr 1; ext; simp
  rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd,
    compactWeylNumerator_compactWeylShift_eq_vandermondeProd,
    compactWeylNumerator_compactWeylShift_eq_vandermondeProd, endoscopicCrossVandermonde,
    ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
    Fin.append_right]
  change (∏ i : Fin n₁, ∏ j ∈ Finset.Ioi (Fin.castAdd n₂ i), f (θ₁ i) (Fin.append θ₁ θ₂ j)) *
      (∏ i : Fin n₂, ∏ j ∈ Finset.Ioi (Fin.natAdd n₁ i), f (θ₂ i) (Fin.append θ₁ θ₂ j)) =
    (∏ i : Fin n₁, ∏ j ∈ Finset.Ioi i, f (θ₁ i) (θ₁ j)) *
      (∏ i : Fin n₂, ∏ j ∈ Finset.Ioi i, f (θ₂ i) (θ₂ j)) *
      (∏ i : Fin n₁, ∏ j : Fin n₂, f (θ₁ i) (θ₂ j))
  have hL : ∀ i : Fin n₁, (∏ j ∈ Finset.Ioi (Fin.castAdd n₂ i), f (θ₁ i) (Fin.append θ₁ θ₂ j)) =
      (∏ j ∈ Finset.Ioi i, f (θ₁ i) (θ₁ j)) * (∏ j : Fin n₂, f (θ₁ i) (θ₂ j)) := fun i ↦ by
    rw [hIoi, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]; congr 1
    · rw [hIoi]; refine Finset.prod_congr rfl fun j _ ↦ by
        simp only [finSumFinEquiv_apply_left, Fin.append_left]; exact if_congr Iff.rfl rfl rfl
    · refine Finset.prod_congr rfl fun j _ ↦ by
        simp only [finSumFinEquiv_apply_right, Fin.append_right]
        exact ite_eq_left (by change i.1 < n₁ + j.1; have := i.2; omega)
  have hR : ∀ i : Fin n₂, (∏ j ∈ Finset.Ioi (Fin.natAdd n₁ i), f (θ₂ i) (Fin.append θ₁ θ₂ j)) =
      ∏ j ∈ Finset.Ioi i, f (θ₂ i) (θ₂ j) := fun i ↦ by
    rw [hIoi, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type,
      Finset.prod_eq_one (fun j _ ↦ by
        simp only [finSumFinEquiv_apply_left]
        exact ite_eq_right (by change ¬(n₁ + i.1 < j.1); have := j.2; omega)), one_mul, hIoi]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [finSumFinEquiv_apply_right, Fin.append_right]
      exact if_congr (by change n₁ + i.1 < n₁ + j.1 ↔ i.1 < j.1; omega) rfl rfl
  simp_rw [hL, hR]; rw [Finset.prod_mul_distrib]; ring

/-- Bi-alternating numerator endoscopic transfer
$\mathcal{A}^{\mathrm{endo}}_{n_1, n_2}(\mu)(\theta_1, \theta_2) =
\sum_{w \in W^H} \mathrm{sgn}(w)\,A_{\mu \circ w|_1}(\theta_1)\,A_{\mu \circ w|_2}(\theta_2)$. -/
@[expose]
def endoscopicNumeratorTransfer {n₁ n₂ : ℕ} (μ : Fin (n₁ + n₂) → ℤ)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : ℂ :=
  ∑ w ∈ shufflePermFinset n₁ n₂,
    Equiv.Perm.sign w •
      (compactWeylNumerator (fun i : Fin n₁ ↦ μ (w (Fin.castAdd n₂ i))) θ₁ *
        compactWeylNumerator (fun j : Fin n₂ ↦ μ (w (Fin.natAdd n₁ j))) θ₂)

private lemma sum_shufflePermFinset_eq_subtype {n₁ n₂ : ℕ} {A : Type*} [AddCommMonoid A]
    [Fintype { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w }]
    (f : Equiv.Perm (Fin (n₁ + n₂)) → A) :
    (∑ w ∈ shufflePermFinset n₁ n₂, f w) =
      ∑ w : { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w }, f w.1 :=
  Finset.sum_bij (fun w hw ↦ ⟨w, (mem_shufflePermFinset w).mp hw⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w _ ↦ ⟨w.1, (mem_shufflePermFinset w.1).mpr w.2, rfl⟩) (fun _ _ ↦ rfl)

/-- **Master Weyl-Numerator Endoscopic Identity**. -/
theorem endoscopicNumeratorTransfer_eq_compactWeylNumerator {n₁ n₂ : ℕ}
    (μ : Fin (n₁ + n₂) → ℤ) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    endoscopicNumeratorTransfer μ θ₁ θ₂ = compactWeylNumerator μ (Fin.append θ₁ θ₂) := by
  classical
  unfold endoscopicNumeratorTransfer; rw [sum_shufflePermFinset_eq_subtype]
  simp_rw [compactWeylNumerator_eq_det, Matrix.det_apply']; simp only [Matrix.of_apply]
  rw [← Equiv.sum_comp (parabolicCosetEquiv n₁ n₂).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  rw [parabolicCosetEquiv_symm_apply, map_mul, sign_parabolicBlockPermHom]
  simp only [Units.smul_def, zsmul_eq_mul]
  have hprod : (∏ k : Fin n₁, Complex.exp (Complex.I * (μ (w.1 (Fin.castAdd n₂ (σ₁ k))) : ℂ) *
        (θ₁ k : ℂ))) *
      (∏ k : Fin n₂, Complex.exp (Complex.I * (μ (w.1 (Fin.natAdd n₁ (σ₂ k))) : ℂ) *
        (θ₂ k : ℂ))) =
      ∏ k : Fin (n₁ + n₂), Complex.exp (Complex.I *
        (μ ((w.1 * parabolicBlockPermHom n₁ n₂ (σ₁, σ₂)) k) : ℂ) *
          ((Fin.append θ₁ θ₂ k : ℝ) : ℂ)) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
      simp [parabolicBlockPermHom_castAdd, parabolicBlockPermHom_natAdd]
  rw [← hprod]; push_cast; ring

theorem endoscopicNumeratorTransfer_eq_zero_of_not_injective {n₁ n₂ : ℕ}
    {μ : Fin (n₁ + n₂) → ℤ} (hμ : ¬ Function.Injective μ)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : endoscopicNumeratorTransfer μ θ₁ θ₂ = 0 := by
  rw [endoscopicNumeratorTransfer_eq_compactWeylNumerator]
  exact compactWeylNumerator_eq_zero_of_not_injective hμ (Fin.append θ₁ θ₂)

/-- First-block dominant weight on $\mathrm{U}(n_1)$ attached to $(d, w)$. -/
def endoscopicWeightLeft {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) : TauCeti.DominantWeight n₁ :=
  ⟨fun i ↦ d.1 (w (Fin.castAdd n₂ i)) + compactWeylShift (n₁ + n₂) (w (Fin.castAdd n₂ i)) -
      compactWeylShift n₁ i,
    strictAnti_sub_compactWeylShift_antitone
      ((strictAnti_add_compactWeylShift d.antitone).comp_strictMono hw.1)⟩

/-- Second-block dominant weight on $\mathrm{U}(n_2)$ attached to $(d, w)$. -/
def endoscopicWeightRight {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) : TauCeti.DominantWeight n₂ :=
  ⟨fun j ↦ d.1 (w (Fin.natAdd n₁ j)) + compactWeylShift (n₁ + n₂) (w (Fin.natAdd n₁ j)) -
      compactWeylShift n₂ j,
    strictAnti_sub_compactWeylShift_antitone
      ((strictAnti_add_compactWeylShift d.antitone).comp_strictMono hw.2)⟩

/-- **Infinitesimal Character Invariance (Shifted-Weight Orbit Form)**. -/
theorem endoscopicWeight_shifted_append {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    Fin.append
        (fun i : Fin n₁ ↦ (endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i)
        (fun j : Fin n₂ ↦ (endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j) =
      (fun k : Fin (n₁ + n₂) ↦ d.1 k + compactWeylShift (n₁ + n₂) k) ∘ w := by
  funext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [endoscopicWeightLeft, endoscopicWeightRight]

/-- **Infinitesimal Character Invariance (Doubled Harish-Chandra Parameter Form)**. -/
theorem harishChandraDoubledParam_endoscopicWeight {E : Type*} [Field E] {n₁ n₂ : ℕ}
    (a : (E →+* ℂ) → Fin (n₁ + n₂) → ℤ) (τ : E →+* ℂ) (ha : Antitone (a τ))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    (∀ i : Fin n₁,
      harishChandraDoubledParam (fun _ ↦ (endoscopicWeightLeft ⟨a τ, ha⟩ w hw).1) τ i =
        harishChandraDoubledParam a τ (w (Fin.castAdd n₂ i)) + (n₂ : ℤ)) ∧
    (∀ j : Fin n₂,
      harishChandraDoubledParam (fun _ ↦ (endoscopicWeightRight ⟨a τ, ha⟩ w hw).1) τ j =
        harishChandraDoubledParam a τ (w (Fin.natAdd n₁ j)) + (n₁ : ℤ)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    (rw [← two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam,
      ← two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam]
     dsimp only [endoscopicWeightLeft, endoscopicWeightRight]; push_cast; ring)

theorem endoscopicWeight_injective_pair {n₁ n₂ : ℕ}
    {d₁ d₂ : TauCeti.DominantWeight (n₁ + n₂)} {w₁ w₂ : Equiv.Perm (Fin (n₁ + n₂))}
    (hw₁ : IsShufflePerm n₁ n₂ w₁) (hw₂ : IsShufflePerm n₁ n₂ w₂)
    (hL : endoscopicWeightLeft d₁ w₁ hw₁ = endoscopicWeightLeft d₂ w₂ hw₂)
    (hR : endoscopicWeightRight d₁ w₁ hw₁ = endoscopicWeightRight d₂ w₂ hw₂) :
    d₁ = d₂ ∧ w₁ = w₂ := by
  have happ : (fun k ↦ d₁.1 k + compactWeylShift (n₁ + n₂) k) ∘ w₁ =
      (fun k ↦ d₂.1 k + compactWeylShift (n₁ + n₂) k) ∘ w₂ := by
    rw [← endoscopicWeight_shifted_append d₁ w₁ hw₁, ← endoscopicWeight_shifted_append d₂ w₂ hw₂,
      hL, hR]
  obtain ⟨hμ, hw⟩ := eq_and_perm_eq_of_strictAnti_comp_eq_aux
    (strictAnti_add_compactWeylShift d₁.antitone)
    (strictAnti_add_compactWeylShift d₂.antitone) happ
  exact ⟨Subtype.ext (funext fun k ↦ add_right_cancel (congrFun hμ k)), hw⟩

/-- **Shelstad–Labesse Archimedean Endoscopic Virtual Character Transfer** ($G \to H$). -/
def endoscopicCharacterTransfer {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : ℂ := by
  classical
  exact ∑ w : { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w },
    Equiv.Perm.sign w.1 •
      (compactWeylCharacter (endoscopicWeightLeft d w.1 w.2) θ₁ *
        compactWeylCharacter (endoscopicWeightRight d w.1 w.2) θ₂)

@[fun_prop] theorem continuous_endoscopicCharacterTransfer {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) :
    Continuous (Function.uncurry (endoscopicCharacterTransfer d)) := by
  classical
  refine continuous_finset_sum_aux Finset.univ fun w _ ↦ ?_
  have hs : ∀ (u : ℤˣ) (f : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℂ),
      (fun p ↦ u • f p) = fun p ↦ ((u : ℤ) : ℂ) * f p :=
    fun _ _ ↦ funext fun _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hs]; exact continuous_const.mul (((continuous_compactWeylCharacter _).comp
    continuous_fst).mul ((continuous_compactWeylCharacter _).comp continuous_snd))

/-- **Division-Free Weyl-Denominator Endoscopic Character Identity**. -/
theorem endoscopicCharacterTransfer_mul_denom {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    compactWeylNumerator (compactWeylShift n₁) θ₁ *
        compactWeylNumerator (compactWeylShift n₂) θ₂ *
        endoscopicCharacterTransfer d θ₁ θ₂ =
      compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append θ₁ θ₂) *
        compactWeylCharacter d (Fin.append θ₁ θ₂) := by
  classical
  let μ := fun k : Fin (n₁ + n₂) ↦ d.1 k + compactWeylShift (n₁ + n₂) k
  have hrew : compactWeylNumerator (compactWeylShift n₁) θ₁ *
        compactWeylNumerator (compactWeylShift n₂) θ₂ * endoscopicCharacterTransfer d θ₁ θ₂ =
      endoscopicNumeratorTransfer μ θ₁ θ₂ := by
    unfold endoscopicCharacterTransfer endoscopicNumeratorTransfer
    rw [Finset.mul_sum, sum_shufflePermFinset_eq_subtype]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      show (fun i : Fin n₁ ↦ μ (w.1 (Fin.castAdd n₂ i))) =
        fun i ↦ (endoscopicWeightLeft d w.1 w.2).1 i + compactWeylShift n₁ i from
          funext fun _ ↦ by simp [μ, endoscopicWeightLeft],
      show (fun j : Fin n₂ ↦ μ (w.1 (Fin.natAdd n₁ j))) =
        fun j ↦ (endoscopicWeightRight d w.1 w.2).1 j + compactWeylShift n₂ j from
          funext fun _ ↦ by simp [μ, endoscopicWeightRight],
      ← compactWeylCharacter_mul_denom, ← compactWeylCharacter_mul_denom]; ring
  rw [hrew, endoscopicNumeratorTransfer_eq_compactWeylNumerator, ← compactWeylCharacter_mul_denom,
    mul_comm]

/-- **Everywhere-Valid Cross-Vandermonde Character Identity**. -/
theorem endoscopicCharacterTransfer_eq_crossVandermonde_mul {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    endoscopicCharacterTransfer d θ₁ θ₂ =
      endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂) := by
  have happ : Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ Fin.append p.1 p.2) :=
    continuous_pi fun k ↦ by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [finSumFinEquiv_apply_left, Fin.append_left]
        exact (continuous_apply i).comp continuous_fst
      · simp only [finSumFinEquiv_apply_right, Fin.append_right]
        exact (continuous_apply j).comp continuous_snd
  have hg : Continuous (Function.uncurry fun (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ) ↦
      endoscopicCrossVandermonde a b * compactWeylCharacter d (Fin.append a b)) :=
    (continuous_endoscopicCrossVandermonde n₁ n₂).mul
      ((continuous_compactWeylCharacter d).comp happ)
  refine eq_of_continuous_eq_on_weylReg_prod (continuous_endoscopicCharacterTransfer d) hg
    (fun φ₁ φ₂ h1 h2 ↦ ?_) θ₁ θ₂
  have hmul := endoscopicCharacterTransfer_mul_denom d φ₁ φ₂
  rw [compactWeylNumerator_shift_append] at hmul
  exact mul_left_cancel₀ (mul_ne_zero h1 h2) (by linear_combination hmul)

/-- **Exact $L^2(H)$-Inner-Product and Orthogonality Formula**: norm squared equals
$\binom{n_1 + n_2}{n_1}$ for $d = d'$ and $0$ for $d \ne d'$. -/
theorem integral_endoscopicCharacterTransfer_orthogonality {n₁ n₂ : ℕ}
    (d d' : TauCeti.DominantWeight (n₁ + n₂)) :
    ∫ θ₁ in Set.Icc (0 : Fin n₁ → ℝ) (fun _ ↦ 2 * Real.pi),
      ∫ θ₂ in Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight n₁ θ₁ : ℂ) * (compactWeylMeasureWeight n₂ θ₂ : ℂ) *
          (endoscopicCharacterTransfer d θ₁ θ₂ * star (endoscopicCharacterTransfer d' θ₁ θ₂)) =
    if d = d' then (Nat.choose (n₁ + n₂) n₁ : ℂ) else 0 := by
  classical
  let W := { w : Equiv.Perm (Fin (n₁ + n₂)) // IsShufflePerm n₁ n₂ w }
  let K (n : ℕ) (u v : TauCeti.DominantWeight n) (θ : Fin n → ℝ) : ℂ :=
    (compactWeylMeasureWeight n θ : ℂ) *
      (compactWeylCharacter u θ * star (compactWeylCharacter v θ))
  have hK : ∀ (n : ℕ) (u v : TauCeti.DominantWeight n), Continuous (K n u v) := fun n u v ↦
    (Complex.continuous_ofReal.comp (continuous_compactWeylMeasureWeight n)).mul
      ((continuous_compactWeylCharacter u).mul
        (continuous_star.comp (continuous_compactWeylCharacter v)))
  let c (p : W × W) : ℂ :=
    ((Equiv.Perm.sign p.1.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2.1 : ℤ) : ℂ)
  let L₁ (p : W × W) := endoscopicWeightLeft d p.1.1 p.1.2
  let L₂ (p : W × W) := endoscopicWeightLeft d' p.2.1 p.2.2
  let R₁ (p : W × W) := endoscopicWeightRight d p.1.1 p.1.2
  let R₂ (p : W × W) := endoscopicWeightRight d' p.2.1 p.2.2
  have hpt : ∀ θ₁ θ₂, (compactWeylMeasureWeight n₁ θ₁ : ℂ) *
        (compactWeylMeasureWeight n₂ θ₂ : ℂ) *
        (endoscopicCharacterTransfer d θ₁ θ₂ * star (endoscopicCharacterTransfer d' θ₁ θ₂)) =
      ∑ p : W × W, c p * K n₁ (L₁ p) (L₂ p) θ₁ * K n₂ (R₁ p) (R₂ p) θ₂ := fun θ₁ θ₂ ↦ by
    unfold endoscopicCharacterTransfer
    rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_; dsimp only [c, K, L₁, L₂, R₁, R₂]
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, star_mul', star_mul',
      star_intCast]; ring
  simp_rw [hpt, show ∀ θ₁, (∫ θ₂ in Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ 2 * Real.pi),
      ∑ p : W × W, c p * K n₁ (L₁ p) (L₂ p) θ₁ * K n₂ (R₁ p) (R₂ p) θ₂) =
      ∑ p : W × W, c p * K n₁ (L₁ p) (L₂ p) θ₁ * (if R₁ p = R₂ p then (1 : ℂ) else 0) from
    fun θ₁ ↦ by
      rw [@integral_finset_sum_complex _ _ _ _ Finset.univ
        (fun p θ₂ ↦ c p * K n₁ (L₁ p) (L₂ p) θ₁ * K n₂ (R₁ p) (R₂ p) θ₂)
        (fun p _ ↦ (continuous_const.mul (hK n₂ (R₁ p) (R₂ p))).integrableOn_Icc)]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [MeasureTheory.integral_const_mul]; exact congrArg _
          (integral_compactWeylCharacter_orthonormal _ _)]
  rw [@integral_finset_sum_complex _ _ _ _ Finset.univ
    (fun p θ₁ ↦ c p * K n₁ (L₁ p) (L₂ p) θ₁ * (if R₁ p = R₂ p then (1 : ℂ) else 0))
    (fun p _ ↦ ((continuous_const.mul (hK n₁ (L₁ p) (L₂ p))).mul
      continuous_const).integrableOn_Icc),
    show (∑ p : W × W, ∫ θ₁ in Set.Icc (0 : Fin n₁ → ℝ) (fun _ ↦ 2 * Real.pi),
        c p * K n₁ (L₁ p) (L₂ p) θ₁ * (if R₁ p = R₂ p then (1 : ℂ) else 0)) =
      ∑ p : W × W, if L₁ p = L₂ p ∧ R₁ p = R₂ p then c p else 0 from
    Finset.sum_congr rfl fun p _ ↦ by
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
        show (∫ θ₁ in Set.Icc (0 : Fin n₁ → ℝ) (fun _ ↦ 2 * Real.pi), K n₁ (L₁ p) (L₂ p) θ₁) =
          if L₁ p = L₂ p then (1 : ℂ) else 0 from integral_compactWeylCharacter_orthonormal _ _]
      by_cases h1 : L₁ p = L₂ p <;> by_cases h2 : R₁ p = R₂ p <;> simp [h1, h2],
    Fintype.sum_prod_type]
  by_cases hdd : d = d'
  · subst hdd; rw [ite_eq_left rfl, show (∑ w : W, ∑ w' : W,
        if L₁ (w, w') = L₂ (w, w') ∧ R₁ (w, w') = R₂ (w, w') then c (w, w') else 0) =
        ∑ _w : W, (1 : ℂ) from Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left ⟨rfl, rfl⟩]; exact unit_int_mul_self_complex (Equiv.Perm.sign w.1)
      · exact fun w' _ hne ↦ ite_eq_right fun ⟨hL, hR⟩ ↦
          hne (Subtype.ext (endoscopicWeight_injective_pair w.2 w'.2 hL hR).2).symm
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ w)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_congr (shufflePermEquivPowersetCard n₁ n₂), Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hdd]
    exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun w' _ ↦
      ite_eq_right fun ⟨hL, hR⟩ ↦ hdd (endoscopicWeight_injective_pair w.2 w'.2 hL hR).1

/-- **Unique Shuffle Sorting of Disjoint Strictly Decreasing Tuples**. -/
theorem existsUnique_shuffle_sort_strictAnti {n₁ n₂ : ℕ}
    {μ₁ : Fin n₁ → ℤ} {μ₂ : Fin n₂ → ℤ} (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    (hdisj : ∀ (i : Fin n₁) (j : Fin n₂), μ₁ i ≠ μ₂ j) :
    ∃! w : Equiv.Perm (Fin (n₁ + n₂)),
      IsShufflePerm n₁ n₂ w ∧ StrictAnti (fun k ↦ Fin.append μ₁ μ₂ (w⁻¹ k)) := by
  let μ : Fin (n₁ + n₂) → ℤ := Fin.append μ₁ μ₂
  have hμ_inj : Function.Injective μ := fun a b hab ↦ by
    obtain ⟨i₁ | j₁, rfl⟩ := finSumFinEquiv.surjective a <;>
      obtain ⟨i₂ | j₂, rfl⟩ := finSumFinEquiv.surjective b
    · exact congrArg (finSumFinEquiv ∘ Sum.inl) (hμ₁.injective (by simpa [μ] using hab))
    · exact False.elim (hdisj i₁ j₂ (by simpa [μ] using hab))
    · exact False.elim (hdisj i₂ j₁ (by simpa [μ] using hab.symm))
    · exact congrArg (finSumFinEquiv ∘ Sum.inr) (hμ₂.injective (by simpa [μ] using hab))
  let S : Finset ℤ := Finset.univ.image μ
  have hS : S.card = n₁ + n₂ := by
    rw [Finset.card_image_of_injective _ hμ_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin (n₁ + n₂) ≃o S := S.orderIsoOfFin hS
  let w : Equiv.Perm (Fin (n₁ + n₂)) := Equiv.ofBijective
    (fun k ↦ Fin.rev (e.symm ⟨μ k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))
    (Finite.injective_iff_bijective.mp fun a b hab ↦
      hμ_inj (congrArg Subtype.val (e.symm.injective (Fin.rev_injective hab))))
  have hμ_inv : ∀ k, μ (w⁻¹ k) = (e (Fin.rev k)).1 := fun k ↦ by
    have h : (e (Fin.rev (w (w⁻¹ k)))).1 = μ (w⁻¹ k) := by
      change (e (Fin.rev (Fin.rev (e.symm ⟨μ (w⁻¹ k), _⟩)))).1 = _
      rw [Fin.rev_rev, OrderIso.apply_symm_apply]
    rw [perm_apply_inv_self_aux] at h; exact h.symm
  have hsa : StrictAnti (fun k ↦ μ (w⁻¹ k)) := fun a b hab ↦ by
    dsimp only; rw [hμ_inv a, hμ_inv b]; exact e.strictMono (Fin.rev_lt_rev.mpr hab)
  refine ⟨w, ⟨⟨fun i₁ i₂ hlt ↦ by
      have h1 : μ (w⁻¹ (w (Fin.castAdd n₂ i₂))) < μ (w⁻¹ (w (Fin.castAdd n₂ i₁))) := by
        rw [perm_inv_apply_self_aux, perm_inv_apply_self_aux]; simpa [μ] using hμ₁ hlt
      by_contra hge; exact not_lt_of_ge (hsa.antitone (not_lt.mp hge)) h1, fun j₁ j₂ hlt ↦ by
      have h2 : μ (w⁻¹ (w (Fin.natAdd n₁ j₂))) < μ (w⁻¹ (w (Fin.natAdd n₁ j₁))) := by
        rw [perm_inv_apply_self_aux, perm_inv_apply_self_aux]; simpa [μ] using hμ₂ hlt
      by_contra hge; exact not_lt_of_ge (hsa.antitone (not_lt.mp hge)) h2⟩, hsa⟩,
    fun w' ⟨_, hsa'⟩ ↦ (eq_and_perm_eq_of_strictAnti_comp_eq_aux hsa' hsa (funext fun k ↦ by
      simp only [Function.comp_apply, perm_inv_apply_self_aux]; rfl)).2⟩

/-- **Harish-Chandra / Shelstad–Rogawski Archimedean Endoscopic Character Lift** ($H \to G$). -/
def endoscopicCharacterLift {n₁ n₂ : ℕ}
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂)
    (θ : Fin (n₁ + n₂) → ℝ) : ℂ := by
  classical
  let μ := Fin.append (fun i ↦ d₁.1 i + compactWeylShift n₁ i)
    (fun j ↦ d₂.1 j + compactWeylShift n₂ j)
  exact if h : ∃ w : Equiv.Perm (Fin (n₁ + n₂)),
      IsShufflePerm n₁ n₂ w ∧ StrictAnti (fun k ↦ μ (w⁻¹ k)) then
    let w := Classical.choose h
    Equiv.Perm.sign w • compactWeylCharacter
      ⟨fun k ↦ μ (w⁻¹ k) - compactWeylShift (n₁ + n₂) k,
        strictAnti_sub_compactWeylShift_antitone (Classical.choose_spec h).2⟩ θ
  else 0

@[fun_prop]
theorem continuous_endoscopicCharacterLift {n₁ n₂ : ℕ}
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂) :
    Continuous (endoscopicCharacterLift d₁ d₂) := by
  classical
  unfold endoscopicCharacterLift; dsimp only; split_ifs with h
  · rw [show (fun θ ↦ Equiv.Perm.sign (Classical.choose h) • compactWeylCharacter _ θ) =
        fun θ ↦ ((Equiv.Perm.sign (Classical.choose h) : ℤ) : ℂ) * compactWeylCharacter _ θ from
      funext fun _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
    exact continuous_const.mul (continuous_compactWeylCharacter _)
  · exact continuous_const

/-- **Singular-Weight Vanishing for `endoscopicCharacterLift`**. -/
theorem endoscopicCharacterLift_eq_zero_of_collision {n₁ n₂ : ℕ}
    {d₁ : TauCeti.DominantWeight n₁} {d₂ : TauCeti.DominantWeight n₂}
    (hcoll : ∃ (i : Fin n₁) (j : Fin n₂),
      d₁.1 i + compactWeylShift n₁ i = d₂.1 j + compactWeylShift n₂ j)
    (θ : Fin (n₁ + n₂) → ℝ) : endoscopicCharacterLift d₁ d₂ θ = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := hcoll; unfold endoscopicCharacterLift; dsimp only
  refine dite_eq_right fun ⟨w, _, hsa⟩ ↦ castAdd_ne_natAdd i j (w.injective (hsa.injective ?_))
  rw [perm_inv_apply_self_aux, perm_inv_apply_self_aux, Fin.append_left, Fin.append_right]
  exact hij

/-- **Exact Weyl-Numerator Endoscopic Lift Identity**. -/
theorem endoscopicCharacterLift_mul_denom {n₁ n₂ : ℕ}
    (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    let μ := Fin.append (fun i ↦ d₁.1 i + compactWeylShift n₁ i)
      (fun j ↦ d₂.1 j + compactWeylShift n₂ j)
    endoscopicCharacterLift d₁ d₂ (Fin.append θ₁ θ₂) *
        compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append θ₁ θ₂) =
      compactWeylNumerator μ (Fin.append θ₁ θ₂) ∧
    endoscopicCharacterLift d₁ d₂ (Fin.append θ₁ θ₂) *
        compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append θ₁ θ₂) =
      endoscopicNumeratorTransfer μ θ₁ θ₂ := by
  classical
  intro μ
  have hmain : endoscopicCharacterLift d₁ d₂ (Fin.append θ₁ θ₂) *
      compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append θ₁ θ₂) =
      compactWeylNumerator μ (Fin.append θ₁ θ₂) := by
    unfold endoscopicCharacterLift; dsimp only; split_ifs with h
    · set w := Classical.choose h
      rw [Units.smul_def, zsmul_eq_mul, mul_assoc, compactWeylCharacter_mul_denom,
        show (fun k ↦ μ (w⁻¹ k) - compactWeylShift (n₁ + n₂) k + compactWeylShift (n₁ + n₂) k) =
          μ ∘ (w⁻¹ : Equiv.Perm _) from funext fun _ ↦ sub_add_cancel _ _,
        compactWeylNumerator_comp_perm_left, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul,
        ← mul_assoc, unit_int_mul_self_complex, one_mul]
    · rw [zero_mul]; symm
      refine compactWeylNumerator_eq_zero_of_not_injective (fun hinj ↦ h ?_) _
      obtain ⟨w, hw, _⟩ := existsUnique_shuffle_sort_strictAnti
        (strictAnti_add_compactWeylShift d₁.antitone)
        (strictAnti_add_compactWeylShift d₂.antitone) (fun i j hij ↦
          castAdd_ne_natAdd i j (hinj (by simp [μ, hij])))
      exact ⟨w, hw⟩
  exact ⟨hmain, hmain.trans (endoscopicNumeratorTransfer_eq_compactWeylNumerator μ θ₁ θ₂).symm⟩

theorem endoscopicCharacterLift_of_endoscopicWeight {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) (θ : Fin (n₁ + n₂) → ℝ) :
    endoscopicCharacterLift (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) θ =
      Equiv.Perm.sign w • compactWeylCharacter d θ := by
  have hcont : Continuous (fun φ : Fin (n₁ + n₂) → ℝ ↦
      Equiv.Perm.sign w • compactWeylCharacter d φ) := by
    have : (fun φ ↦ Equiv.Perm.sign w • compactWeylCharacter d φ) =
        fun φ ↦ ((Equiv.Perm.sign w : ℤ) : ℂ) * compactWeylCharacter d φ :=
      funext fun _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [this]; exact continuous_const.mul (continuous_compactWeylCharacter d)
  refine eq_of_continuous_eq_on_weylReg (continuous_endoscopicCharacterLift _ _) hcont
    (fun φ hφ ↦ mul_right_cancel₀ hφ ?_) θ
  have hφ' : φ = Fin.append (fun i ↦ φ (Fin.castAdd n₂ i)) (fun j ↦ φ (Fin.natAdd n₁ j)) :=
    funext fun k ↦ by obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  rw [show endoscopicCharacterLift (endoscopicWeightLeft d w hw) (endoscopicWeightRight d w hw) φ *
      compactWeylNumerator (compactWeylShift (n₁ + n₂)) φ = compactWeylNumerator
        (Fin.append (fun i ↦ (endoscopicWeightLeft d w hw).1 i + compactWeylShift n₁ i)
          (fun j ↦ (endoscopicWeightRight d w hw).1 j + compactWeylShift n₂ j)) φ by
      conv_lhs => rw [hφ']
      conv_rhs => rw [hφ']
      exact (endoscopicCharacterLift_mul_denom _ _ _ _).1,
    endoscopicWeight_shifted_append d w hw, compactWeylNumerator_comp_perm_left,
    ← compactWeylCharacter_mul_denom, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    mul_assoc]

end EndoscopicCharacterTransferAndLift

/-! ### 3. Conjugate-Dual Involution, Endoscopic Parity Signs, and Arthur Packet Compatibility -/

section ConjugateDualityAndArthurPackets

private lemma compactWeylShift_add_rev (n : ℕ) (k : Fin n) :
    compactWeylShift n k + compactWeylShift n (Fin.rev k) = (n : ℤ) - 1 := by
  rw [compactWeylShift_rev, compactWeylShift_eq]; omega

private lemma compactWeylNumerator_rev_neg {n : ℕ} (μ : Fin n → ℤ) (θ : Fin n → ℝ) :
    compactWeylNumerator (fun k ↦ -μ (Fin.rev k) + ((n : ℤ) - 1)) θ =
      (∏ k : Fin n, Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * (θ k : ℂ))) *
        (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) *
          star (compactWeylNumerator μ θ)) := by
  have hadd : ∀ (ν : Fin n → ℤ) (c : ℤ), compactWeylNumerator (fun k ↦ ν k + c) θ =
      (∏ k : Fin n, Complex.exp (Complex.I * (c : ℂ) * (θ k : ℂ))) *
        compactWeylNumerator ν θ := fun ν c ↦ by
    rw [compactWeylNumerator_eq_det, compactWeylNumerator_eq_det, Matrix.det_apply',
      Matrix.det_apply']; simp only [Matrix.of_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_left_comm]; congr 1; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  change compactWeylNumerator (fun k ↦ ((-μ) ∘ (Fin.revPerm (n := n))) k + ((n : ℤ) - 1)) θ = _
  rw [hadd, compactWeylNumerator_comp_perm_left, ← star_compactWeylNumerator, Units.smul_def,
    zsmul_eq_mul]

/-- **Contragredient Character Duality on $\mathrm{U}(n)$**:
$\chi_{d^*}(\theta) = \overline{\chi_d(\theta)}$. -/
theorem compactWeylCharacter_dual {n : ℕ} (d : TauCeti.DominantWeight n) (θ : Fin n → ℝ) :
    compactWeylCharacter d.dual θ = star (compactWeylCharacter d θ) := by
  refine eq_of_continuous_eq_on_weylReg (continuous_compactWeylCharacter d.dual)
    (continuous_star.comp (continuous_compactWeylCharacter d))
    (fun φ hφ ↦ mul_right_cancel₀ hφ ?_) θ
  have h0 := compactWeylNumerator_rev_neg (compactWeylShift n) φ
  rw [show (fun k : Fin n ↦ -compactWeylShift n (Fin.rev k) + ((n : ℤ) - 1)) =
      compactWeylShift n from funext fun k ↦ by have := compactWeylShift_add_rev n k; omega] at h0
  change compactWeylCharacter d.dual φ * compactWeylNumerator (compactWeylShift n) φ =
    star (compactWeylCharacter d φ) * compactWeylNumerator (compactWeylShift n) φ
  rw [compactWeylCharacter_mul_denom,
    show (fun k : Fin n ↦ d.dual.1 k + compactWeylShift n k) =
      fun k ↦ -(d.1 (Fin.rev k) + compactWeylShift n (Fin.rev k)) + ((n : ℤ) - 1) from
      funext fun k ↦ by
        have := compactWeylShift_add_rev n k; simp only [TauCeti.DominantWeight.dual_apply]; omega,
    compactWeylNumerator_rev_neg (fun k ↦ d.1 k + compactWeylShift n k),
    ← compactWeylCharacter_mul_denom d φ, star_mul']
  conv_rhs => rw [h0]
  ring

/-- Conjugate-dual involution on $(n_1, n_2)$-shuffles:
$w^\vee = w_0^{(n_1 + n_2)} \cdot w \cdot (w_0^{(n_1)} \oplus w_0^{(n_2)})$. -/
def shuffleDual {n₁ n₂ : ℕ} (w : Equiv.Perm (Fin (n₁ + n₂))) : Equiv.Perm (Fin (n₁ + n₂)) :=
  Fin.revPerm * w * parabolicBlockPermHom n₁ n₂ (Fin.revPerm, Fin.revPerm)

theorem isShufflePerm_shuffleDual {n₁ n₂ : ℕ} {w : Equiv.Perm (Fin (n₁ + n₂))}
    (hw : IsShufflePerm n₁ n₂ w) : IsShufflePerm n₁ n₂ (shuffleDual w) :=
  ⟨fun _ _ h ↦ by
      simp only [shuffleDual, Equiv.Perm.mul_apply, parabolicBlockPermHom_castAdd,
        Fin.revPerm_apply]
      exact Fin.rev_lt_rev.mpr (hw.1 (Fin.rev_lt_rev.mpr h)),
   fun _ _ h ↦ by
      simp only [shuffleDual, Equiv.Perm.mul_apply, parabolicBlockPermHom_natAdd, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.mpr (hw.2 (Fin.rev_lt_rev.mpr h))⟩

theorem shuffleDual_involutive (n₁ n₂ : ℕ) :
    Function.Involutive (shuffleDual (n₁ := n₁) (n₂ := n₂)) := fun w ↦ by
  unfold shuffleDual
  have hr : ∀ m : ℕ, (Fin.revPerm (n := m)) * Fin.revPerm = 1 :=
    fun m ↦ Equiv.ext fun _ ↦ by simp [Fin.rev_rev]
  simp only [mul_assoc]; rw [← map_mul, Prod.mk_mul_mk, hr n₁, hr n₂]
  change Fin.revPerm * (Fin.revPerm * (w * parabolicBlockPermHom n₁ n₂ 1)) = w
  rw [map_one, mul_one, ← mul_assoc, hr, one_mul]

/-- **Sign Transformation of `shuffleDual`**:
$\mathrm{sgn}(w^\vee) = (-1)^{n_1 n_2}\,\mathrm{sgn}(w)$. -/
theorem sign_shuffleDual {n₁ n₂ : ℕ} (w : Equiv.Perm (Fin (n₁ + n₂))) :
    Equiv.Perm.sign (shuffleDual w) = (-1 : ℤˣ) ^ (n₁ * n₂) * Equiv.Perm.sign w := by
  unfold shuffleDual
  rw [map_mul, map_mul, sign_parabolicBlockPermHom, sign_revPerm, sign_revPerm, sign_revPerm]
  have hchoose : Nat.choose (n₁ + n₂) 2 = Nat.choose n₁ 2 + Nat.choose n₂ 2 + n₁ * n₂ := by
    rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    have h2 : (n₁ + n₂) * (n₁ + n₂ - 1) = n₁ * (n₁ - 1) + n₂ * (n₂ - 1) + 2 * (n₁ * n₂) := by
      rcases n₁ with _ | n₁ <;> rcases n₂ with _ | n₂ <;> simp; ring
    have hev : ∀ m : ℕ, 2 ∣ m * (m - 1) := fun m ↦ by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    obtain ⟨a, ha⟩ := hev n₁; obtain ⟨b, hb⟩ := hev n₂; rw [h2, ha, hb]; omega
  rw [hchoose, pow_add, pow_add]; apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsq : ∀ k : ℕ, ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 :=
    fun k ↦ by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-1 : ℤ) ^ (n₁ * n₂) * (Equiv.Perm.sign w : ℤ) *
    ((-1 : ℤ) ^ n₂.choose 2 * (-1 : ℤ) ^ n₂.choose 2 * hsq (n₁.choose 2) + hsq (n₂.choose 2))

theorem neg_one_pow_mul_eq_endoscopicParitySign_pow (n₁ n₂ : ℕ) :
    (-1 : ℤˣ) ^ (n₁ * n₂) = endoscopicParitySign (n₁ + n₂) n₁ ^ n₁ ∧
      (-1 : ℤˣ) ^ (n₁ * n₂) = endoscopicParitySign (n₁ + n₂) n₂ ^ n₂ := by
  rw [endoscopicParitySign_add_left, endoscopicParitySign_add_right, ← pow_mul, ← pow_mul,
    mul_comm n₂ n₁]; exact ⟨rfl, rfl⟩

theorem endoscopicWeight_dual {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w) :
    endoscopicWeightLeft d.dual (shuffleDual w) (isShufflePerm_shuffleDual hw) =
      (endoscopicWeightLeft d w hw).dual.shift (n₂ : ℤ) ∧
    endoscopicWeightRight d.dual (shuffleDual w) (isShufflePerm_shuffleDual hw) =
      (endoscopicWeightRight d w hw).dual.shift (n₁ : ℤ) := by
  refine ⟨Subtype.ext (funext fun i ↦ ?_), Subtype.ext (funext fun j ↦ ?_)⟩
  · have h1 := compactWeylShift_add_rev (n₁ + n₂) (w (Fin.castAdd n₂ (Fin.rev i)))
    have h2 := compactWeylShift_add_rev n₁ i; push_cast at h1
    simp only [endoscopicWeightLeft, shuffleDual, Equiv.Perm.mul_apply,
      parabolicBlockPermHom_castAdd, Fin.revPerm_apply, TauCeti.DominantWeight.shift_apply,
      TauCeti.DominantWeight.dual_apply, Fin.rev_rev]; omega
  · have h1 := compactWeylShift_add_rev (n₁ + n₂) (w (Fin.natAdd n₁ (Fin.rev j)))
    have h2 := compactWeylShift_add_rev n₂ j; push_cast at h1
    simp only [endoscopicWeightRight, shuffleDual, Equiv.Perm.mul_apply,
      parabolicBlockPermHom_natAdd, Fin.revPerm_apply, TauCeti.DominantWeight.shift_apply,
      TauCeti.DominantWeight.dual_apply, Fin.rev_rev]; omega

/-- **Conjugate-Dual Transformation Law for `endoscopicCharacterTransfer`**. -/
theorem endoscopicCharacterTransfer_dual {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    endoscopicCharacterTransfer d.dual θ₁ θ₂ =
      (-1 : ℂ) ^ (n₁ * n₂) *
        (∏ i : Fin n₁, Complex.exp (Complex.I * (n₂ : ℂ) * (θ₁ i : ℂ))) *
        (∏ j : Fin n₂, Complex.exp (Complex.I * (n₁ : ℂ) * (θ₂ j : ℂ))) *
        star (endoscopicCharacterTransfer d θ₁ θ₂) := by
  let e (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hmul1 : ∀ t : ℝ, e t * star (e t) = 1 := fun t ↦ by
    change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hcross : endoscopicCrossVandermonde θ₁ θ₂ = (-1 : ℂ) ^ (n₁ * n₂) *
      (∏ i : Fin n₁, Complex.exp (Complex.I * (n₂ : ℂ) * (θ₁ i : ℂ))) *
      (∏ j : Fin n₂, Complex.exp (Complex.I * (n₁ : ℂ) * (θ₂ j : ℂ))) *
      star (endoscopicCrossVandermonde θ₁ θ₂) := by
    change (∏ i : Fin n₁, ∏ j : Fin n₂, (e (θ₁ i) - e (θ₂ j))) = _
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [show e (θ₁ i) - e (θ₂ j) = (-1 : ℂ) * e (θ₁ i) * e (θ₂ j) * star (e (θ₁ i) - e (θ₂ j))
        by rw [star_sub]; linear_combination -e (θ₁ i) * hmul1 (θ₂ j) + e (θ₂ j) * hmul1 (θ₁ i)]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← Finset.prod_pow]
    have hpow : ∀ (m : ℕ) (t : ℝ), e t ^ m = Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) :=
      fun m t ↦ by dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]; change _ = _ * star (∏ i : Fin n₁, ∏ j : Fin n₂, (e (θ₁ i) - e (θ₂ j)))
    simp_rw [star_prod]; ring
  rw [endoscopicCharacterTransfer_eq_crossVandermonde_mul d.dual,
    endoscopicCharacterTransfer_eq_crossVandermonde_mul d, compactWeylCharacter_dual, star_mul']
  conv_lhs => rw [hcross]
  ring

/-- Centralizer parity bit in $S_\psi = (\mathbb{Z} / 2\mathbb{Z})^1$ matching $(-1)^{n_1 n_2}$. -/
@[expose]
def endoscopicDualSignBit (n₁ n₂ : ℕ) : Fin 1 → Bool := fun _ ↦ (n₁ * n₂) % 2 == 1

theorem packetSignChar_endoscopicDualSignBit (n₁ n₂ : ℕ) :
    packetSignChar (endoscopicDualSignBit n₁ n₂) (fun _ ↦ true) = (-1 : ℂ) ^ (n₁ * n₂) := by
  rw [show (fun _ : Fin 1 ↦ true) = packetTwoGroupSingle (0 : Fin 1) from
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl,
    packetSignChar_single_right]
  unfold endoscopicDualSignBit
  rcases Nat.even_or_odd (n₁ * n₂) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show (n₁ * n₂) % 2 = 0 by omega, hk, ← two_mul, pow_mul]; norm_num
  · rw [show (n₁ * n₂) % 2 = 1 by omega, hk, pow_add, pow_mul]; norm_num

/-- Archimedean $A$-packet endoscopic trace on $S_\psi = (\mathbb{Z} / 2\mathbb{Z})^1$. -/
@[expose]
def arthurEndoscopicPacketTrace {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
    (κ : Fin 1 → Bool) (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) (s : Fin 1 → Bool) : ℂ :=
  if s 0 then packetSignChar κ s * endoscopicCharacterTransfer d θ₁ θ₂
  else endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂)

theorem arthurEndoscopicPacketTrace_eq_signChar_mul {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (κ : Fin 1 → Bool)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) (s : Fin 1 → Bool) :
    arthurEndoscopicPacketTrace d κ θ₁ θ₂ s =
      packetSignChar κ s * endoscopicCharacterTransfer d θ₁ θ₂ := by
  unfold arthurEndoscopicPacketTrace; cases hs : s 0
  · rw [ite_eq_right Bool.false_ne_true,
      show s = fun _ ↦ false from funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hs,
      packetSignChar_false_right, one_mul, endoscopicCharacterTransfer_eq_crossVandermonde_mul]
  · exact ite_eq_left rfl

theorem packetMultiplicityProj_arthurEndoscopicPacketTrace {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (κ ε : Fin 1 → Bool)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    packetMultiplicityProj (arthurEndoscopicPacketTrace d κ θ₁ θ₂) ε =
      (if ε = κ then endoscopicCharacterTransfer d θ₁ θ₂ else 0) ∧
    packetMultiplicityProj (fun s ↦ packetSignChar (endoscopicDualSignBit n₁ n₂) s *
        arthurEndoscopicPacketTrace d κ θ₁ θ₂ s) ε =
      if ε = packetTwoGroupMul (endoscopicDualSignBit n₁ n₂) κ then
        endoscopicCharacterTransfer d θ₁ θ₂ else 0 := by
  have hproj : ∀ κ' : Fin 1 → Bool,
      packetMultiplicityProj (arthurEndoscopicPacketTrace d κ' θ₁ θ₂) ε =
        if ε = κ' then endoscopicCharacterTransfer d θ₁ θ₂ else 0 := fun κ' ↦ by
    rw [show arthurEndoscopicPacketTrace d κ' θ₁ θ₂ = fun s ↦ ∑ η : Fin 1 → Bool,
          packetSignChar η s * (if η = κ' then endoscopicCharacterTransfer d θ₁ θ₂ else 0) from
        funext fun s ↦ by rw [arthurEndoscopicPacketTrace_eq_signChar_mul]; simp,
      packetMultiplicityProj_of_signExpansion]
  refine ⟨hproj κ, ?_⟩
  rw [show (fun s ↦ packetSignChar (endoscopicDualSignBit n₁ n₂) s *
        arthurEndoscopicPacketTrace d κ θ₁ θ₂ s) =
      arthurEndoscopicPacketTrace d (packetTwoGroupMul (endoscopicDualSignBit n₁ n₂) κ) θ₁ θ₂ from
    funext fun s ↦ by
      simp only [arthurEndoscopicPacketTrace_eq_signChar_mul,
        packetSignChar_packetTwoGroupMul_left, mul_assoc]]
  exact hproj _

end ConjugateDualityAndArthurPackets

/-! ### 4. Concrete Realizations and Hypothesis-Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

private lemma compactWeylNumerator_one_eq (μ : Fin 1 → ℤ) (θ : Fin 1 → ℝ) :
    compactWeylNumerator μ θ = Complex.exp (Complex.I * (μ 0 : ℂ) * (θ 0 : ℂ)) := by
  rw [compactWeylNumerator_eq_det, Matrix.det_fin_one]; rfl

private lemma fin_two_lt_eq {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 :=
  ⟨Fin.ext (by have := i.2; have := j.2; omega), Fin.ext (by have := i.2; have := j.2; omega)⟩

private lemma two_one_shuffles_ne :
    let w₀ : Equiv.Perm (Fin 3) := 1; let w₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ := by
  intro w₀ w₁ w₂
  exact ⟨fun h ↦ by have hv := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 1).1) h
                    have : (w₁ 1).1 = 2 := rfl; change 1 = _ at hv; omega,
    fun h ↦ by have hv := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0).1) h
               have : (w₂ 0).1 = 1 := rfl; change 0 = _ at hv; omega,
    fun h ↦ by have hv := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0).1) h
               have : (w₁ 0).1 = 0 := rfl; have : (w₂ 0).1 = 1 := rfl; omega⟩

/-- **Exact Enumeration of $(1, 1)$-Shuffles for $\mathrm{U}(1) \times \mathrm{U}(1)
\hookrightarrow \mathrm{U}(2)$**: $W^H = \{1, (0\ 1)\}$ with signs $+1, -1$. -/
theorem shufflePermFinset_one_one :
    shufflePermFinset 1 1 = {1, Equiv.swap (0 : Fin 2) 1} ∧ (shufflePermFinset 1 1).card = 2 ∧
      Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) = 1 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦
    Fin.zero_ne_one (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h)
  refine ⟨(Finset.eq_of_subset_of_card_le (fun _ _ ↦ (mem_shufflePermFinset _).mpr
      ⟨fun i j h ↦ absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _),
       fun i j h ↦ absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)⟩)
      (by rw [card_shufflePermFinset, Finset.card_pair hne]; rfl)).symm,
    by rw [card_shufflePermFinset]; rfl, map_one _, Equiv.Perm.sign_swap Fin.zero_ne_one⟩

/-- **Closed-Form Evaluation for $\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(2)$** with $L^2$-norm squared equal to $2$. -/
theorem endoscopicCharacterTransfer_one_one (d : TauCeti.DominantWeight 2)
    (θ₁ θ₂ : Fin 1 → ℝ) :
    endoscopicCharacterTransfer d θ₁ θ₂ =
      Complex.exp (Complex.I * ((d.1 0 + 1 : ℤ) : ℂ) * (θ₁ 0 : ℂ)) *
          Complex.exp (Complex.I * (d.1 1 : ℂ) * (θ₂ 0 : ℂ)) -
        Complex.exp (Complex.I * (d.1 1 : ℂ) * (θ₁ 0 : ℂ)) *
          Complex.exp (Complex.I * ((d.1 0 + 1 : ℤ) : ℂ) * (θ₂ 0 : ℂ)) ∧
      (∫ φ₁ in Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 2 * Real.pi),
        ∫ φ₂ in Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 2 * Real.pi),
          (compactWeylMeasureWeight 1 φ₁ : ℂ) * (compactWeylMeasureWeight 1 φ₂ : ℂ) *
            (endoscopicCharacterTransfer d φ₁ φ₂ *
              star (endoscopicCharacterTransfer d φ₁ φ₂))) = 2 := by
  have h1 := endoscopicCharacterTransfer_mul_denom d θ₁ θ₂
  rw [compactWeylNumerator_shift_one, compactWeylNumerator_shift_one, one_mul, one_mul, mul_comm,
    compactWeylCharacter_mul_denom, ← endoscopicNumeratorTransfer_eq_compactWeylNumerator] at h1
  refine ⟨?_, by rw [integral_endoscopicCharacterTransfer_orthogonality, ite_eq_left rfl]; norm_num⟩
  rw [h1]; unfold endoscopicNumeratorTransfer
  rw [shufflePermFinset_one_one.1, Finset.sum_pair (fun h ↦ Fin.zero_ne_one
      (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h)), map_one,
    Equiv.Perm.sign_swap Fin.zero_ne_one, one_smul, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, ← sub_eq_add_neg]; simp only [compactWeylNumerator_one_eq]
  simp [compactWeylShift_eq]

/-- **Exact Enumeration of $(2, 1)$-Shuffles for Rogawski's $\mathrm{U}(2) \times \mathrm{U}(1)
\hookrightarrow \mathrm{U}(3)$**: $W^H = \{1,\; (1\ 2),\; (0\ 1)(1\ 2)\}$ with signs
$+1, -1, +1$. -/
theorem shufflePermFinset_two_one :
    let w₀ : Equiv.Perm (Fin 3) := 1; let w₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    shufflePermFinset 2 1 = {w₀, w₁, w₂} ∧ (shufflePermFinset 2 1).card = 3 ∧
      Equiv.Perm.sign w₀ = 1 ∧ Equiv.Perm.sign w₁ = -1 ∧ Equiv.Perm.sign w₂ = 1 := by
  intro w₀ w₁ w₂
  have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have h01 : (0 : Fin 3) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  obtain ⟨hw01, hw02, hw12⟩ := two_one_shuffles_ne
  have hsub : ({w₀, w₁, w₂} : Finset _) ⊆ shufflePermFinset 2 1 := fun w hw ↦ by
    rw [mem_shufflePermFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact isShufflePerm_one 2 1
    · exact ⟨fun _ _ h ↦ by rcases fin_two_lt_eq h with ⟨rfl, rfl⟩; decide,
        fun i j h ↦ absurd h (by rw [Subsingleton.elim i j]; simp)⟩
    · exact ⟨fun _ _ h ↦ by rcases fin_two_lt_eq h with ⟨rfl, rfl⟩; decide,
        fun i j h ↦ absurd h (by rw [Subsingleton.elim i j]; simp)⟩
  have hcard : (shufflePermFinset 2 1).card ≤ ({w₀, w₁, w₂} : Finset _).card := by
    rw [card_shufflePermFinset, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw01, hw02⟩),
      Finset.card_pair hw12]; rfl
  refine ⟨(Finset.eq_of_subset_of_card_le hsub hcard).symm, by rw [card_shufflePermFinset]; rfl,
    map_one _, Equiv.Perm.sign_swap h12, ?_⟩
  rw [map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]; apply Units.ext; norm_num

/-- **Rogawski Three-Term Endoscopic Numerator Expansion on $\mathrm{U}(2) \times \mathrm{U}(1)
\hookrightarrow \mathrm{U}(3)$** with signs $+1, -1, +1$ and trivial-weight $L^2$-norm² $= 3$. -/
theorem endoscopicNumeratorTransfer_two_one (μ : Fin 3 → ℤ) (θ₁ : Fin 2 → ℝ) (θ₂ : Fin 1 → ℝ) :
    endoscopicNumeratorTransfer (n₁ := 2) (n₂ := 1) μ θ₁ θ₂ =
      compactWeylNumerator ![μ 0, μ 1] θ₁ * Complex.exp (Complex.I * (μ 2 : ℂ) * (θ₂ 0 : ℂ)) -
        compactWeylNumerator ![μ 0, μ 2] θ₁ * Complex.exp (Complex.I * (μ 1 : ℂ) * (θ₂ 0 : ℂ)) +
        compactWeylNumerator ![μ 1, μ 2] θ₁ * Complex.exp (Complex.I * (μ 0 : ℂ) * (θ₂ 0 : ℂ)) ∧
      (let d₀ : TauCeti.DominantWeight 3 := ⟨0, fun _ _ _ ↦ le_rfl⟩
      endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) d₀ θ₁ θ₂ =
        (Complex.exp (Complex.I * (θ₁ 0 : ℂ)) - Complex.exp (Complex.I * (θ₂ 0 : ℂ))) *
          (Complex.exp (Complex.I * (θ₁ 1 : ℂ)) - Complex.exp (Complex.I * (θ₂ 0 : ℂ))) ∧
      (∫ φ₁ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        ∫ φ₂ in Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 2 * Real.pi),
          (compactWeylMeasureWeight 2 φ₁ : ℂ) * (compactWeylMeasureWeight 1 φ₂ : ℂ) *
            (endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) d₀ φ₁ φ₂ *
              star (endoscopicCharacterTransfer (n₁ := 2) (n₂ := 1) d₀ φ₁ φ₂))) = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · let w₀ : Equiv.Perm (Fin 3) := 1; let w₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    obtain ⟨hw01, hw02, hw12⟩ := two_one_shuffles_ne
    have hs := shufflePermFinset_two_one; unfold endoscopicNumeratorTransfer
    rw [hs.1, Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw01, hw02⟩),
      Finset.sum_pair hw12, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
      one_smul, one_smul, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      compactWeylNumerator_one_eq, compactWeylNumerator_one_eq, compactWeylNumerator_one_eq,
      show (fun i : Fin 2 ↦ μ (w₀ (Fin.castAdd 1 i))) = ![μ 0, μ 1] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show (fun i : Fin 2 ↦ μ (w₁ (Fin.castAdd 1 i))) = ![μ 0, μ 2] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show (fun i : Fin 2 ↦ μ (w₂ (Fin.castAdd 1 i))) = ![μ 1, μ 2] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show w₀ (Fin.natAdd 2 (0 : Fin 1)) = 2 from rfl,
      show w₁ (Fin.natAdd 2 (0 : Fin 1)) = 1 from rfl,
      show w₂ (Fin.natAdd 2 (0 : Fin 1)) = 0 from rfl]; ring
  · rw [endoscopicCharacterTransfer_eq_crossVandermonde_mul, compactWeylCharacter_zero, mul_one]
    unfold endoscopicCrossVandermonde; rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  · rw [integral_endoscopicCharacterTransfer_orthogonality, ite_eq_left rfl]; norm_num

/-- **Sharpness Counterexample 1 (Singular-Weight Cancellation)**. -/
theorem exists_singular_weight_endoscopic_vanishing :
    ∃ (d₁ d₂ : TauCeti.DominantWeight 1) (μ : Fin 2 → ℤ),
      d₁.1 0 + compactWeylShift 1 0 = d₂.1 0 + compactWeylShift 1 0 ∧
      (∀ θ : Fin 2 → ℝ, endoscopicCharacterLift d₁ d₂ θ = 0) ∧
      (∀ (θ₁ θ₂ : Fin 1 → ℝ), endoscopicNumeratorTransfer (n₁ := 1) (n₂ := 1) μ θ₁ θ₂ = 0) ∧
      (∫ θ in Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight 2 θ : ℂ) *
          (endoscopicCharacterLift d₁ d₂ θ * star (endoscopicCharacterLift d₁ d₂ θ))) ≠ 2 := by
  let d₀ : TauCeti.DominantWeight 1 := ⟨0, fun _ _ _ ↦ le_rfl⟩
  have hl : ∀ θ : Fin 2 → ℝ, endoscopicCharacterLift d₀ d₀ θ = 0 := fun θ ↦
    endoscopicCharacterLift_eq_zero_of_collision (d₁ := d₀) (d₂ := d₀) ⟨0, 0, rfl⟩ θ
  refine ⟨d₀, d₀, ![0, 0], rfl, hl, fun θ₁ θ₂ ↦
    endoscopicNumeratorTransfer_eq_zero_of_not_injective (n₁ := 1) (n₂ := 1)
      (fun hinj ↦ Fin.zero_ne_one (hinj rfl)) θ₁ θ₂, ?_⟩
  simp only [hl, zero_mul, mul_zero, MeasureTheory.integral_zero]; norm_num

/-- **Sharpness Counterexample 2 (Non-Shuffle Permutation Fails Dominance)**. -/
theorem exists_nonShuffle_perm_fails_dominance :
    ∃ τ : Equiv.Perm (Fin 3), ¬ IsShufflePerm 2 1 τ ∧
      ¬ StrictAnti (fun i : Fin 2 ↦ compactWeylShift 3 (τ (Fin.castAdd 1 i))) ∧
      ¬ Antitone (fun i : Fin 2 ↦
        compactWeylShift 3 (τ (Fin.castAdd 1 i)) - compactWeylShift 2 i) := by
  refine ⟨Equiv.swap 0 1,
    fun hw ↦ absurd (hw.1 (show (0 : Fin 2) < 1 by norm_num))
      (by change ¬((1 : Fin 3) < 0); norm_num),
    fun hsa ↦ by
      have h := hsa (show (0 : Fin 2) < 1 by norm_num); simp [compactWeylShift_eq] at h,
    fun hant ↦ by
      have h := hant (show (0 : Fin 2) ≤ 1 by norm_num); simp [compactWeylShift_eq] at h⟩

/-- **Sharpness Counterexample 3 (Sign-Omission Failure on a $G$-Regular Torus Element)**. -/
theorem exists_unsigned_shuffle_sum_ne_weylNumerator :
    ∃ (μ : Fin 2 → ℤ) (θ₁ θ₂ : Fin 1 → ℝ), StrictAnti μ ∧
      compactWeylNumerator (compactWeylShift 2) (Fin.append θ₁ θ₂) ≠ 0 ∧
      (∑ w ∈ shufflePermFinset 1 1,
        compactWeylNumerator (fun i : Fin 1 ↦ μ (w (Fin.castAdd 1 i))) θ₁ *
          compactWeylNumerator (fun j : Fin 1 ↦ μ (w (Fin.natAdd 1 j))) θ₂) = 0 ∧
      compactWeylNumerator μ (Fin.append θ₁ θ₂) = 2 ∧
      (∑ w ∈ shufflePermFinset 1 1,
        compactWeylNumerator (fun i : Fin 1 ↦ μ (w (Fin.castAdd 1 i))) θ₁ *
          compactWeylNumerator (fun j : Fin 1 ↦ μ (w (Fin.natAdd 1 j))) θ₂) ≠
        compactWeylNumerator μ (Fin.append θ₁ θ₂) := by
  let θ₁ : Fin 1 → ℝ := fun _ ↦ 0; let θ₂ : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hA : compactWeylNumerator (compactWeylShift 2) (Fin.append θ₁ θ₂) = 2 := by
    rw [compactWeylNumerator_shift_two, show Fin.append θ₁ θ₂ 0 = 0 from rfl,
      show Fin.append θ₁ θ₂ 1 = Real.pi from rfl, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hexp]; norm_num
  have huns : (∑ w ∈ shufflePermFinset 1 1,
      compactWeylNumerator (fun i : Fin 1 ↦ compactWeylShift 2 (w (Fin.castAdd 1 i))) θ₁ *
        compactWeylNumerator (fun j : Fin 1 ↦ compactWeylShift 2 (w (Fin.natAdd 1 j))) θ₂) = 0 := by
    rw [shufflePermFinset_one_one.1, Finset.sum_pair (fun h ↦ Fin.zero_ne_one
        (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h))]
    simp only [compactWeylNumerator_one_eq]; simp [θ₁, θ₂, compactWeylShift_eq, hexp]
  exact ⟨compactWeylShift 2, θ₁, θ₂, strictAnti_compactWeylShift 2, by rw [hA]; norm_num, huns,
    hA, by rw [huns, hA]; norm_num⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
