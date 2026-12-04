module

public import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.Naturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Explicit Simplicial Prism Homotopies on Normalized Simplex Chain Maps

Given morphisms $\varphi, \psi : K \to L$ of cochain complexes of $R$-modules equipped with a
nonpositive cochain homotopy $(h^d : K^d \to L^{d-1})_{d \le 0}$ (or a global cochain homotopy
$H : \mathrm{Homotopy}\;\varphi\;\psi$), this module constructs an explicit simplicial prism
morphism $\mathrm{Ch}_{\Delta}(K) \otimes \Delta[1] \to \mathrm{Ch}_{\Delta}(L)$ and the
resulting simplicial homotopy between `CochainComplex.simplexChainMapsMap φ` and
`CochainComplex.simplexChainMapsMap ψ`.

## Main declarations

* `CochainComplex.simplexChainMapsPrism`: explicit prism morphism
  `K.simplexChainMaps ⊗ Δ[1] ⟶ L.simplexChainMaps` attached to a nonpositive cochain homotopy.
* `CochainComplex.simplexChainMapsPrism_def`, `CochainComplex.simplexChainMapsPrism_app_val_empty`,
  `CochainComplex.simplexChainMapsPrism_app_val_of_empty`,
  `CochainComplex.simplexChainMapsPrism_app_val_of_card_one`: value formulas for the prism.
* `CochainComplex.simplexChainMapsHomotopyOfLeZero`,
  `CochainComplex.simplexChainMapsHomotopyOfLeZero_h`, `CochainComplex.simplexChainMapsHomotopy`:
  explicit simplicial homotopies on `simplexChainMaps` from nonpositive and global cochain
  homotopies.
-/

public section

open CategoryTheory Opposite Simplicial HomologicalComplex ComplexShape Finset MonoidalCategory

namespace CochainComplex

section PrismHomotopy

universe v u

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

private lemma d_XIsoOfEq_apply {i i' j : ℤ} (e : i = i') (x : L.X i) :
    (L.d i' j).hom ((L.XIsoOfEq e).hom x) = (L.d i j).hom x := by subst e; simp

private lemma hom_d_f_apply (φ : K ⟶ L) (d : ℤ) (x : K.X d) :
    (L.d d (d + 1)).hom ((φ.f d).hom x) = (φ.f (d + 1)).hom ((K.d d (d + 1)).hom x) :=
  congr($(φ.comm d (d + 1)).hom x)

private noncomputable def prismVal {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ) :
    L.X d :=
  if #(J.filter fun j ↦ τ j = 1) = 0 then (φ.f d).hom (g.val J d)
  else if #(J.filter fun j ↦ τ j = 1) = 1 then
    if hd_le : d ≤ -1 then
      (ψ.f d).hom (g.val J d) + (#(J.filter fun j ↦ τ j = 0) : ℤ).negOnePow •
        (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom
          (h (d + 1) (by omega) (g.val (J.filter fun j ↦ τ j = 0) (d + 1)))
    else (ψ.f d).hom (g.val J d)
  else (ψ.f d).hom (g.val J d)

private lemma prismVal_def {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ) :
    prismVal φ ψ h g τ J d =
      if #(J.filter fun j ↦ τ j = 1) = 0 then (φ.f d).hom (g.val J d)
      else if #(J.filter fun j ↦ τ j = 1) = 1 then
        if hd_le : d ≤ -1 then
          (ψ.f d).hom (g.val J d) + (#(J.filter fun j ↦ τ j = 0) : ℤ).negOnePow •
            (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom
              (h (d + 1) (by omega) (g.val (J.filter fun j ↦ τ j = 0) (d + 1)))
        else (ψ.f d).hom (g.val J d)
      else (ψ.f d).hom (g.val J d) := rfl

private lemma prismVal_of_card_zero {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ)
    (h0 : #(J.filter fun j ↦ τ j = 1) = 0) :
    prismVal φ ψ h g τ J d = (φ.f d).hom (g.val J d) := by
  rw [prismVal_def, ite_eq_left h0]

private lemma prismVal_of_card_one_of_le {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ)
    (h1 : #(J.filter fun j ↦ τ j = 1) = 1) (hd_le : d ≤ -1) :
    prismVal φ ψ h g τ J d =
      (ψ.f d).hom (g.val J d) + (#(J.filter fun j ↦ τ j = 0) : ℤ).negOnePow •
        (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom
          (h (d + 1) (by omega) (g.val (J.filter fun j ↦ τ j = 0) (d + 1))) := by
  rw [prismVal_def, ite_eq_right (by omega), ite_eq_left h1, dite_eq_left hd_le]

private lemma prismVal_of_card_one_of_not_le {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ)
    (h1 : #(J.filter fun j ↦ τ j = 1) = 1) (hd_le : ¬ d ≤ -1) :
    prismVal φ ψ h g τ J d = (ψ.f d).hom (g.val J d) := by
  rw [prismVal_def, ite_eq_right (by omega), ite_eq_left h1, dite_eq_right hd_le]

private lemma prismVal_of_two_le {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ)
    (h2 : 2 ≤ #(J.filter fun j ↦ τ j = 1)) :
    prismVal φ ψ h g τ J d = (ψ.f d).hom (g.val J d) := by
  rw [prismVal_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma card_filter_zero_add_one {n : ℕ} (τ : Fin (n + 1) →o Fin 2)
    (J : Finset (Fin (n + 1))) :
    #(J.filter fun j ↦ τ j = 0) + #(J.filter fun j ↦ τ j = 1) = #J := by
  have heq : (J.filter fun j ↦ ¬ τ j = 0) = (J.filter fun j ↦ τ j = 1) := filter_congr fun j _ ↦
    ⟨Fin.eq_one_of_ne_zero _, fun h1 h0 ↦ by simp [h0] at h1⟩
  simpa only [heq] using card_filter_add_card_filter_not (s := J) (fun j ↦ τ j = 0)

private lemma lt_of_tau_zero_one {n : ℕ} {τ : Fin (n + 1) →o Fin 2} {a b : Fin (n + 1)}
    (ha : τ a = 0) (hb : τ b = 1) : a < b :=
  lt_of_le_of_ne (τ.monotone.reflect_lt (by simp [ha, hb]) |>.le) fun hab ↦ by
    subst hab; simp [ha] at hb

private lemma prismVal_eq_zero_of_ne {n : ℕ} (φ ψ : K ⟶ L)
    (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1))) (g : K.SimplexChainMap n)
    (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1))) (d : ℤ) (hd : d + #J ≠ 1) :
    prismVal φ ψ h g τ J d = 0 := by
  rw [prismVal_def]; split_ifs with h0 h1 h2
  · rw [g.val_eq_zero_of_ne J d hd, map_zero]
  · have := card_filter_zero_add_one τ J
    rw [g.val_eq_zero_of_ne J d hd, g.val_eq_zero_of_ne _ _ (by omega), map_zero, map_zero,
      map_zero, smul_zero, add_zero]
  · rw [g.val_eq_zero_of_ne J d hd, map_zero]
  · rw [g.val_eq_zero_of_ne J d hd, map_zero]

private lemma prismVal_empty {n : ℕ} (φ ψ : K ⟶ L) (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) (d : ℤ) :
    prismVal φ ψ h g τ ∅ d = 0 := by
  rw [prismVal_of_card_zero _ _ _ _ _ _ _ (by simp), g.val_empty', map_zero]

private lemma filter_lt_of_tau_zero {n : ℕ} (τ : Fin (n + 1) →o Fin 2)
    (J : Finset (Fin (n + 1))) {j : Fin (n + 1)} (hj0 : τ j = 0) :
    (J.filter fun s ↦ s < j) = ((J.filter fun s ↦ τ s = 0).filter fun s ↦ s < j) := by
  ext s; simp only [mem_filter]
  refine ⟨fun ⟨hs, hsj⟩ ↦ ⟨⟨hs, ?_⟩, hsj⟩, fun ⟨⟨hs, _⟩, hsj⟩ ↦ ⟨hs, hsj⟩⟩
  by_contra hs0
  exact absurd (lt_of_tau_zero_one hj0 (Fin.eq_one_of_ne_zero _ hs0)) hsj.not_gt

private lemma erase_filter_eq_of_ne {n : ℕ} (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1)))
    {j : Fin (n + 1)} (b : Fin 2) (hj : τ j ≠ b) :
    ((J.erase j).filter fun s ↦ τ s = b) = J.filter fun s ↦ τ s = b := by
  ext s; simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hs⟩, hsb⟩ ↦ ⟨hs, hsb⟩, fun ⟨hs, hsb⟩ ↦ ⟨⟨fun e ↦ hj (e ▸ hsb), hs⟩, hsb⟩⟩

private lemma erase_filter_of_pair {n : ℕ} (τ : Fin (n + 1) →o Fin 2) (J : Finset (Fin (n + 1)))
    {u v : Fin (n + 1)} (huv : u ≠ v) (hvJ : v ∈ J) (hτu : τ u = 1) (hτv : τ v = 1)
    (hJ1 : (J.filter fun s ↦ τ s = 1) = {u, v}) :
    #((J.erase u).filter fun s ↦ τ s = 1) = 1 ∧
      ((J.erase u).filter fun s ↦ τ s = 0) = (J.filter fun s ↦ τ s = 0) := by
  refine ⟨?_, erase_filter_eq_of_ne τ J 0 (by simp [hτu])⟩
  have heq : ((J.erase u).filter fun s ↦ τ s = 1) = {v} := by
    ext s; simp only [mem_filter, mem_erase, mem_singleton]
    refine ⟨fun ⟨⟨hne, hs⟩, hs1⟩ ↦ ?_, fun hs_eq ↦ hs_eq ▸ ⟨⟨huv.symm, hvJ⟩, hτv⟩⟩
    have hsJ1 : s ∈ (J.filter fun s ↦ τ s = 1) := mem_filter.2 ⟨hs, hs1⟩
    rw [hJ1, mem_insert, mem_singleton] at hsJ1; exact hsJ1.resolve_left hne
  rw [heq, card_singleton]

section WithHomotopyData

variable (φ ψ : K ⟶ L) (h : ∀ d : ℤ, d ≤ 0 → (K.X d →ₗ[R] L.X (d - 1)))
  (h₀ : ∀ x : K.X 0, (K.d 0 1).hom x = 0 →
    (φ.f 0).hom x - (ψ.f 0).hom x = (L.d (0 - 1) 0).hom (h 0 le_rfl x))
  (hd : ∀ (d : ℤ) (hd' : d < 0) (x : K.X d),
    (φ.f d).hom x - (ψ.f d).hom x = (L.d (d - 1) d).hom (h d hd'.le x) +
      (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom (h (d + 1) (by omega) ((K.d d (d + 1)).hom x)))

include h₀ hd in
private lemma d_prismVal_card_one {n : ℕ} (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2)
    (J : Finset (Fin (n + 1))) (d : ℤ) (hdJ : d + #J = 1)
    (hk1 : #(J.filter fun j ↦ τ j = 1) = 1) :
    (L.d d (d + 1)).hom (prismVal φ ψ h g τ J d) =
      ∑ j ∈ J, (#(J.filter fun s ↦ s < j) : ℤ).negOnePow •
        prismVal φ ψ h g τ (J.erase j) (d + 1) := by
  set J₀ := J.filter fun j ↦ τ j = 0; set J₁ := J.filter fun j ↦ τ j = 1
  have hpart : J₀ ∪ J₁ = J := by
    ext j; simp only [J₀, J₁, mem_union, mem_filter]
    rcases eq_or_ne (τ j) 0 with h0 | h0 <;> [simp [h0]; simp [Fin.eq_one_of_ne_zero _ h0]]
  have hcard : #J₀ + #J₁ = #J := card_filter_zero_add_one τ J
  obtain ⟨m, hm⟩ := card_eq_one.1 hk1
  have hmJ1 : m ∈ J₁ := hm ▸ mem_singleton_self m
  have hmJ : m ∈ J := (mem_filter.1 hmJ1).1
  have hτm : τ m = 1 := (mem_filter.1 hmJ1).2
  have hm_not_J0 : m ∉ J₀ := fun hm0 ↦ by have := (mem_filter.1 hm0).2; simp [hτm] at this
  have hJ_erase_m : J.erase m = J₀ := by
    rw [← hpart, union_comm, hm, singleton_union, erase_insert hm_not_J0]
  have hlt_m : (J.filter fun s ↦ s < m) = J₀ := by
    ext s; simp only [J₀, mem_filter]
    refine ⟨fun ⟨hs, hsm⟩ ↦ ⟨hs, by_contra fun hs0 ↦ ?_⟩,
      fun ⟨hs, hs0⟩ ↦ ⟨hs, lt_of_tau_zero_one hs0 hτm⟩⟩
    have hsm' : s ∈ J₁ := mem_filter.2 ⟨hs, Fin.eq_one_of_ne_zero _ hs0⟩
    rw [hm, mem_singleton] at hsm'; exact hsm.ne hsm'
  rcases Nat.eq_zero_or_pos #J₀ with hr0 | hrpos
  · have hJ_eq : J = {m} := by rw [← hpart, card_eq_zero.1 hr0, empty_union, hm]
    obtain rfl : d = 0 := by rw [hJ_eq, card_singleton] at hdJ; omega
    subst hJ_eq
    have hvalJ : prismVal φ ψ h g τ {m} 0 = (ψ.f 0).hom (g.val {m} 0) :=
      prismVal_of_card_one_of_not_le φ ψ h g τ {m} 0 (by simpa [J₁] using hk1) (by omega)
    rw [hvalJ, hom_d_f_apply ψ 0 (g.val {m} 0), g.d_val_singleton, map_zero]; simp [prismVal_empty]
  · set r := #J₀; have hd_le : d ≤ -1 := by omega
    have hvalJ : prismVal φ ψ h g τ J d = (ψ.f d).hom (g.val J d) + (r : ℤ).negOnePow •
        (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom (h (d + 1) (by omega) (g.val J₀ (d + 1))) :=
      prismVal_of_card_one_of_le φ ψ h g τ J d hk1 hd_le
    have hval_m : prismVal φ ψ h g τ (J.erase m) (d + 1) =
        (φ.f (d + 1)).hom (g.val J₀ (d + 1)) := by
      rw [hJ_erase_m]
      exact prismVal_of_card_zero φ ψ h g τ J₀ (d + 1) (card_eq_zero.2 (filter_eq_empty_iff.2
        fun s hs ↦ by have := (mem_filter.1 hs).2; simp [this]))
    have hsum_split : ∀ f : Fin (n + 1) → L.X (d + 1), ∑ j ∈ J, f j = f m + ∑ j ∈ J₀, f j :=
      fun f ↦ by rw [← insert_erase hmJ, sum_insert (notMem_erase m J), hJ_erase_m]
    have hj_lt : ∀ j ∈ J₀, (J.filter fun s ↦ s < j) = (J₀.filter fun s ↦ s < j) :=
      fun j hj ↦ filter_lt_of_tau_zero τ J (mem_filter.1 hj).2
    have hψ_exp : (ψ.f (d + 1)).hom ((K.d d (d + 1)).hom (g.val J d)) =
        (r : ℤ).negOnePow • (ψ.f (d + 1)).hom (g.val J₀ (d + 1)) +
          ∑ j ∈ J₀, (#(J₀.filter fun s ↦ s < j) : ℤ).negOnePow •
            (ψ.f (d + 1)).hom (g.val (J.erase j) (d + 1)) := by
      rw [g.d_val, map_sum, hsum_split]
      exact congrArg₂ (· + ·)
        (by rw [hlt_m, hJ_erase_m, Units.smul_def, Units.smul_def, map_zsmul])
        (sum_congr rfl fun j hj ↦ by rw [hj_lt j hj, Units.smul_def, Units.smul_def, map_zsmul])
    rw [hvalJ, map_add, hom_d_f_apply ψ d (g.val J d), Units.smul_def, map_zsmul,
      ← Units.smul_def, d_XIsoOfEq_apply (Int.add_sub_cancel d 1), hsum_split, hlt_m, hval_m]
    have hj_f1 : ∀ j ∈ J₀, #((J.erase j).filter fun s ↦ τ s = 1) = 1 := fun j hj ↦ by
      rw [erase_filter_eq_of_ne τ J 1 (by simp [(mem_filter.1 hj).2]), hk1]
    have hj_f0 : ∀ j ∈ J₀, ((J.erase j).filter fun s ↦ τ s = 0) = J₀.erase j := fun j _ ↦ by
      ext s; simp only [J₀, mem_filter, mem_erase]; tauto
    by_cases hd_neg1 : d = -1
    · subst hd_neg1
      obtain ⟨x₀, hx₀⟩ := card_eq_one.1 (show r = 1 by omega)
      have hsum_j0 : ∑ j ∈ J₀, (#(J.filter fun s ↦ s < j) : ℤ).negOnePow •
          prismVal φ ψ h g τ (J.erase j) (-1 + 1) =
          ∑ j ∈ J₀, (#(J₀.filter fun s ↦ s < j) : ℤ).negOnePow •
            (ψ.f (-1 + 1)).hom (g.val (J.erase j) (-1 + 1)) :=
        sum_congr rfl fun j hj ↦ by
          rw [hj_lt j hj, prismVal_of_card_one_of_not_le φ ψ h g τ (J.erase j) (-1 + 1)
            (hj_f1 j hj) (by omega)]
      have hh0 : (φ.f (-1 + 1)).hom (g.val J₀ (-1 + 1)) -
          (ψ.f (-1 + 1)).hom (g.val J₀ (-1 + 1)) =
          (L.d (-1 + 1 - 1) (-1 + 1)).hom (h (-1 + 1) (by omega) (g.val J₀ (-1 + 1))) :=
        h₀ (g.val J₀ 0) (by rw [hx₀]; exact g.d_val_singleton x₀ 0)
      rw [hsum_j0, hψ_exp, ← hh0, smul_sub]; abel
    · have hd1_lt : d + 1 < 0 := by omega
      let fIso := (L.XIsoOfEq (Int.add_sub_cancel (d + 1) 1)).hom.hom
      have hval_j : ∀ j ∈ J₀, prismVal φ ψ h g τ (J.erase j) (d + 1) =
          (ψ.f (d + 1)).hom (g.val (J.erase j) (d + 1)) + (-(r : ℤ).negOnePow) •
            fIso (h (d + 1 + 1) (by omega) (g.val (J₀.erase j) (d + 1 + 1))) := fun j hj ↦ by
        have := card_erase_of_mem hj
        have hsr : (#(J₀.erase j) : ℤ).negOnePow = -(r : ℤ).negOnePow := by
          rw [show (r : ℤ) = #(J₀.erase j) + 1 by omega, Int.negOnePow_succ, neg_neg]
        rw [prismVal_of_card_one_of_le φ ψ h g τ (J.erase j) (d + 1) (hj_f1 j hj) (by omega),
          hj_f0 j hj, hsr]
      have hdval : fIso (h (d + 1 + 1) (by omega)
          ((K.d (d + 1) (d + 1 + 1)).hom (g.val J₀ (d + 1)))) =
          ∑ j ∈ J₀, (#(J₀.filter fun s ↦ s < j) : ℤ).negOnePow •
            fIso (h (d + 1 + 1) (by omega) (g.val (J₀.erase j) (d + 1 + 1))) := by
        refine (congrArg (fun x ↦ fIso (h (d + 1 + 1) (by omega) x))
          (g.d_val J₀ (d + 1))).trans ?_
        rw [map_sum, map_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def]
      have hneg : ∑ j ∈ J₀, (#(J₀.filter fun s ↦ s < j) : ℤ).negOnePow • ((-(r : ℤ).negOnePow) •
            fIso (h (d + 1 + 1) (by omega) (g.val (J₀.erase j) (d + 1 + 1)))) =
          -((r : ℤ).negOnePow • fIso (h (d + 1 + 1) (by omega)
            ((K.d (d + 1) (d + 1 + 1)).hom (g.val J₀ (d + 1))))) := by
        refine (sum_congr rfl fun _ _ ↦ smul_comm _ _ _).trans ?_
        rw [← smul_sum, Units.neg_smul, neg_inj]; exact congrArg ((r : ℤ).negOnePow • ·) hdval.symm
      have hsum_j : ∑ j ∈ J₀, (#(J.filter fun s ↦ s < j) : ℤ).negOnePow •
          prismVal φ ψ h g τ (J.erase j) (d + 1) =
          (∑ j ∈ J₀, (#(J₀.filter fun s ↦ s < j) : ℤ).negOnePow •
            (ψ.f (d + 1)).hom (g.val (J.erase j) (d + 1))) -
          (r : ℤ).negOnePow • fIso (h (d + 1 + 1) (by omega)
            ((K.d (d + 1) (d + 1 + 1)).hom (g.val J₀ (d + 1)))) := by
        refine (sum_congr rfl fun j hj ↦ by rw [hj_lt j hj, hval_j j hj, smul_add]).trans ?_
        rw [sum_add_distrib]; exact (congrArg _ hneg).trans (sub_eq_add_neg _ _).symm
      rw [hsum_j, hψ_exp, eq_sub_of_add_eq (hd (d + 1) hd1_lt (g.val J₀ (d + 1))).symm,
        smul_sub, smul_sub]; abel

private lemma d_prismVal_card_two {n : ℕ} (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2)
    (J : Finset (Fin (n + 1))) (d : ℤ) (hk2 : #(J.filter fun j ↦ τ j = 1) = 2) :
    (L.d d (d + 1)).hom (prismVal φ ψ h g τ J d) =
      ∑ j ∈ J, (#(J.filter fun s ↦ s < j) : ℤ).negOnePow •
        prismVal φ ψ h g τ (J.erase j) (d + 1) := by
  set J₀ := J.filter fun j ↦ τ j = 0; set J₁ := J.filter fun j ↦ τ j = 1
  obtain ⟨a, b, hab_ne, hJ1_eq⟩ := card_eq_two.1 hk2
  obtain ⟨m₁, m₂, hm12_lt, hm12_eq⟩ : ∃ m₁ m₂, m₁ < m₂ ∧ J₁ = {m₁, m₂} :=
    (lt_or_gt_of_ne hab_ne).elim (fun h ↦ ⟨a, b, h, hJ1_eq⟩)
      fun h ↦ ⟨b, a, h, by rw [hJ1_eq, pair_comm]⟩
  have hm1J1 : m₁ ∈ J₁ := by rw [hm12_eq]; simp
  have hm2J1 : m₂ ∈ J₁ := by rw [hm12_eq]; simp
  have hm1J : m₁ ∈ J := (mem_filter.1 hm1J1).1; have hm2J : m₂ ∈ J := (mem_filter.1 hm2J1).1
  have hτm1 : τ m₁ = 1 := (mem_filter.1 hm1J1).2; have hτm2 : τ m₂ = 1 := (mem_filter.1 hm2J1).2
  have hvalJ : prismVal φ ψ h g τ J d = (ψ.f d).hom (g.val J d) :=
    prismVal_of_two_le φ ψ h g τ J d hk2.ge
  rw [hvalJ, hom_d_f_apply ψ d (g.val J d), g.d_val, map_sum]
  by_cases hd1_le : d + 1 ≤ -1
  swap
  · refine sum_congr rfl fun j _ ↦ ?_
    have hj_ne0 : #((J.erase j).filter fun s ↦ τ s = 1) ≠ 0 := by
      by_cases hjm1 : j = m₁
      · subst hjm1; exact card_ne_zero.2 ⟨m₂, mem_filter.2 ⟨mem_erase.2 ⟨hm12_lt.ne', hm2J⟩, hτm2⟩⟩
      · exact card_ne_zero.2 ⟨m₁, mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hjm1, hm1J⟩, hτm1⟩⟩
    have hfj : prismVal φ ψ h g τ (J.erase j) (d + 1) =
        (ψ.f (d + 1)).hom (g.val (J.erase j) (d + 1)) := by
      by_cases h1' : #((J.erase j).filter fun s ↦ τ s = 1) = 1
      · exact prismVal_of_card_one_of_not_le φ ψ h g τ (J.erase j) (d + 1) h1' hd1_le
      · exact prismVal_of_two_le φ ψ h g τ (J.erase j) (d + 1) (by omega)
    rw [hfj, Units.smul_def, Units.smul_def, map_zsmul]
  · let w₀ : L.X (d + 1) := (#J₀ : ℤ).negOnePow • (L.XIsoOfEq (Int.add_sub_cancel (d + 1) 1)).hom
      (h (d + 1 + 1) (by omega) (g.val J₀ (d + 1 + 1)))
    have hextra : ∀ j ∈ J,
        (#(J.filter fun s ↦ s < j) : ℤ).negOnePow • prismVal φ ψ h g τ (J.erase j) (d + 1) =
        (#(J.filter fun s ↦ s < j) : ℤ).negOnePow • (ψ.f (d + 1)).hom (g.val (J.erase j) (d + 1)) +
          if j = m₁ then (#(J.filter fun s ↦ s < m₁) : ℤ).negOnePow • w₀
          else if j = m₂ then (#(J.filter fun s ↦ s < m₂) : ℤ).negOnePow • w₀ else 0 := by
      intro j _
      rcases eq_or_ne m₁ j with rfl | hjm1
      · obtain ⟨hf1, hf0⟩ := erase_filter_of_pair τ J hm12_lt.ne hm2J hτm1 hτm2 hm12_eq
        rw [ite_eq_left rfl,
          prismVal_of_card_one_of_le φ ψ h g τ (J.erase m₁) (d + 1) hf1 hd1_le, hf0, smul_add]
      rcases eq_or_ne m₂ j with rfl | hjm2
      · obtain ⟨hf1, hf0⟩ := erase_filter_of_pair τ J hm12_lt.ne' hm1J hτm2 hτm1
          (by change J₁ = {m₂, m₁}; rw [hm12_eq, pair_comm])
        rw [ite_eq_right hm12_lt.ne', ite_eq_left rfl,
          prismVal_of_card_one_of_le φ ψ h g τ (J.erase m₂) (d + 1) hf1 hd1_le, hf0, smul_add]
      · have hf2 : ((J.erase j).filter fun s ↦ τ s = 1) = J₁ := by
          ext s; rw [mem_filter, mem_erase]
          refine ⟨fun ⟨⟨_, hs⟩, hs1⟩ ↦ mem_filter.2 ⟨hs, hs1⟩, fun hsJ1 ↦ ?_⟩
          obtain ⟨hs, hs1⟩ := mem_filter.1 hsJ1; refine ⟨⟨?_, hs⟩, hs1⟩
          rw [hm12_eq, mem_insert, mem_singleton] at hsJ1; rcases hsJ1 with rfl | rfl <;> assumption
        rw [ite_eq_right hjm1.symm, ite_eq_right hjm2.symm, add_zero,
          prismVal_of_two_le φ ψ h g τ (J.erase j) (d + 1) (by rw [hf2, hk2])]
    have hlt1 : (J.filter fun s ↦ s < m₁) = J₀ := by
      ext s; simp only [J₀, mem_filter]
      refine ⟨fun ⟨hs, hsm⟩ ↦ ⟨hs, by_contra fun hs0 ↦ ?_⟩,
        fun ⟨hs, hs0⟩ ↦ ⟨hs, lt_of_tau_zero_one hs0 hτm1⟩⟩
      have hsJ1 : s ∈ J₁ := mem_filter.2 ⟨hs, Fin.eq_one_of_ne_zero _ hs0⟩
      rw [hm12_eq, mem_insert, mem_singleton] at hsJ1
      rcases hsJ1 with rfl | rfl <;> [exact lt_irrefl _ hsm; exact lt_irrefl _ (hm12_lt.trans hsm)]
    have hlt2 : (J.filter fun s ↦ s < m₂) = insert m₁ J₀ := by
      ext s; simp only [J₀, mem_filter, mem_insert]
      refine ⟨fun ⟨hs, hsm⟩ ↦ ?_, ?_⟩
      · rcases eq_or_ne (τ s) 0 with hs0 | hs0
        · exact Or.inr ⟨hs, hs0⟩
        · have hsJ1 : s ∈ J₁ := mem_filter.2 ⟨hs, Fin.eq_one_of_ne_zero _ hs0⟩
          rw [hm12_eq, mem_insert, mem_singleton] at hsJ1
          rcases hsJ1 with rfl | rfl <;> [exact Or.inl rfl; exact absurd hsm (lt_irrefl _)]
      · rintro (rfl | ⟨hs, hs0⟩) <;>
          [exact ⟨hm1J, hm12_lt⟩; exact ⟨hs, lt_of_tau_zero_one hs0 hτm2⟩]
    have hm1_not_J0 : m₁ ∉ J₀ := fun h0 ↦ by have := (mem_filter.1 h0).2; simp [hτm1] at this
    rw [sum_congr rfl hextra, sum_add_distrib]
    have hcancel : (∑ j ∈ J, if j = m₁ then (#(J.filter fun s ↦ s < m₁) : ℤ).negOnePow • w₀
        else if j = m₂ then (#(J.filter fun s ↦ s < m₂) : ℤ).negOnePow • w₀ else 0) = 0 := by
      rw [sum_eq_add_of_mem m₁ m₂ hm1J hm2J hm12_lt.ne fun c _ hc ↦ by
        rw [ite_eq_right hc.1, ite_eq_right hc.2]]
      rw [ite_eq_left rfl, ite_eq_right hm12_lt.ne', ite_eq_left rfl, hlt1, hlt2,
        card_insert_of_notMem hm1_not_J0, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ,
        Units.neg_smul, add_neg_cancel]
    rw [hcancel, add_zero]
    exact sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]

include h₀ hd in
private lemma d_prismVal {n : ℕ} (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2)
    (J : Finset (Fin (n + 1))) (d : ℤ) :
    (L.d d (d + 1)).hom (prismVal φ ψ h g τ J d) =
      ∑ j ∈ J, (#(J.filter fun s ↦ s < j) : ℤ).negOnePow •
        prismVal φ ψ h g τ (J.erase j) (d + 1) := by
  rcases J.eq_empty_or_nonempty with rfl | _
  · simp [prismVal_empty]
  by_cases hdJ : d + #J = 1
  swap
  · rw [prismVal_eq_zero_of_ne φ ψ h g τ J d hdJ, map_zero]
    refine (sum_eq_zero fun j hj ↦ ?_).symm
    have := card_pos.2 ⟨j, hj⟩; have := card_erase_of_mem hj
    rw [prismVal_eq_zero_of_ne φ ψ h g τ (J.erase j) (d + 1) (by omega), smul_zero]
  set J₁ := J.filter fun j ↦ τ j = 1
  by_cases hk0 : #J₁ = 0
  · rw [prismVal_of_card_zero φ ψ h g τ J d hk0, hom_d_f_apply φ d (g.val J d), g.d_val, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : #((J.erase j).filter fun s ↦ τ s = 1) = 0 := Nat.eq_zero_of_le_zero
      ((card_le_card (filter_subset_filter _ (erase_subset j J))).trans (le_of_eq hk0))
    rw [prismVal_of_card_zero φ ψ h g τ (J.erase j) (d + 1) hj1,
      Units.smul_def, Units.smul_def, map_zsmul]
  by_cases hk1 : #J₁ = 1
  · exact d_prismVal_card_one φ ψ h h₀ hd g τ J d hdJ hk1
  by_cases hk2 : #J₁ = 2
  · exact d_prismVal_card_two φ ψ h g τ J d hk2
  · have hvalJ : prismVal φ ψ h g τ J d = (ψ.f d).hom (g.val J d) :=
      prismVal_of_two_le φ ψ h g τ J d (by change 2 ≤ #J₁; omega)
    rw [hvalJ, hom_d_f_apply ψ d (g.val J d), g.d_val, map_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ #((J.erase j).filter fun s ↦ τ s = 1) := by
      by_cases hτj : τ j = 1
      · have hjJ1 : j ∈ J₁ := mem_filter.2 ⟨hj, hτj⟩
        have heq : ((J.erase j).filter fun s ↦ τ s = 1) = J₁.erase j := by
          ext s; simp only [J₁, mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem hjJ1]; omega
      · rw [erase_filter_eq_of_ne τ J 1 hτj]; change 2 ≤ #J₁; omega
    rw [prismVal_of_two_le φ ψ h g τ (J.erase j) (d + 1) hj2,
      Units.smul_def, Units.smul_def, map_zsmul]

private noncomputable def prismSimplexChainMap {n : ℕ}
    (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2) : L.SimplexChainMap n where
  val := prismVal φ ψ h g τ
  val_eq_zero_of_ne := prismVal_eq_zero_of_ne φ ψ h g τ
  val_empty := prismVal_empty φ ψ h g τ 1
  d_val := d_prismVal φ ψ h h₀ hd g τ

private lemma prismVal_map {m n : ℕ} (g : K.SimplexChainMap n) (τ : Fin (n + 1) →o Fin 2)
    (α : Fin (m + 1) →o Fin (n + 1)) (S : Finset (Fin (m + 1))) (d : ℤ) :
    (if #(S.image α) = #S then prismVal φ ψ h g τ (S.image α) d else 0) =
      prismVal φ ψ h (g.map α) (τ.comp α) S d := by
  by_cases hinj : #(S.image α) = #S
  · have hα : Set.InjOn α S := card_image_iff.1 hinj
    have hf (b : Fin 2) : ((S.image α).filter fun j ↦ τ j = b) =
        (S.filter fun u ↦ (τ.comp α) u = b).image α := by
      ext x; simp only [mem_filter, mem_image, OrderHom.comp_coe, Function.comp_apply]
      exact ⟨fun ⟨⟨u, hu, hux⟩, hb⟩ ↦ ⟨u, ⟨hu, hux.symm ▸ hb⟩, hux⟩,
        fun ⟨u, ⟨hu, hb⟩, hux⟩ ↦ ⟨⟨u, hu, hux⟩, hux ▸ hb⟩⟩
    have hc (b : Fin 2) : #((S.image α).filter fun j ↦ τ j = b) =
        #(S.filter fun u ↦ (τ.comp α) u = b) := by
      rw [hf b]; exact card_image_of_injOn (hα.mono (coe_subset.2 (filter_subset _ _)))
    rw [ite_eq_left hinj, prismVal_def, prismVal_def, hc 1, hc 0]
    split_ifs with hk0 hk1 hd_le
    · rw [SimplexChainMap.map_val, ite_eq_left hinj]
    · rw [SimplexChainMap.map_val, ite_eq_left hinj, SimplexChainMap.map_val,
        ite_eq_left (card_image_of_injOn (hα.mono (coe_subset.2 (filter_subset _ _)))), hf 0]
    · rw [SimplexChainMap.map_val, ite_eq_left hinj]
    · rw [SimplexChainMap.map_val, ite_eq_left hinj]
  · rw [ite_eq_right hinj, prismVal_def]
    split_ifs with hk0 hk1 hd_le
    · rw [SimplexChainMap.map_val, ite_eq_right hinj, map_zero]
    · obtain ⟨u₁, hu₁⟩ := card_pos.1 (show 0 < #(S.filter fun u ↦ (τ.comp α) u = 1) by omega)
      have hτu1 : τ (α u₁) = 1 := (mem_filter.1 hu₁).2
      have hnot0 : ¬ Set.InjOn α (S.filter fun u ↦ (τ.comp α) u = 0) := fun h0inj ↦ hinj <|
        card_image_iff.2 fun a ha b hb hab ↦ by
          by_cases ha1 : (τ.comp α) a = 1
          · have ha_eq := card_le_one.1 (le_of_eq hk1) a (mem_filter.2 ⟨ha, ha1⟩) u₁ hu₁
            have hb1 : (τ.comp α) b = 1 := by change τ (α b) = 1; rw [← hab, ha_eq, hτu1]
            exact ha_eq.trans (card_le_one.1 (le_of_eq hk1) b (mem_filter.2 ⟨hb, hb1⟩) u₁ hu₁).symm
          · have ha0 : (τ.comp α) a = 0 := by omega
            have hb0 : (τ.comp α) b = 0 := by change τ (α b) = 0; rw [← hab]; exact ha0
            exact h0inj (mem_filter.2 ⟨ha, ha0⟩) (mem_filter.2 ⟨hb, hb0⟩) hab
      rw [SimplexChainMap.map_val, ite_eq_right hinj, SimplexChainMap.map_val,
        ite_eq_right (fun hc0 ↦ hnot0 (card_image_iff.1 hc0)),
        map_zero, map_zero, map_zero, smul_zero, add_zero]
    · rw [SimplexChainMap.map_val, ite_eq_right hinj, map_zero]
    · rw [SimplexChainMap.map_val, ite_eq_right hinj, map_zero]

/-- Explicit simplicial prism morphism `K.simplexChainMaps ⊗ Δ[1] ⟶ L.simplexChainMaps` attached
to a nonpositive cochain homotopy `h : ∀ d ≤ 0, K.X d →ₗ[R] L.X (d - 1)` from `φ` to `ψ`. -/
noncomputable def simplexChainMapsPrism :
    K.simplexChainMaps ⊗ (Δ[1] : SSet.{v}) ⟶ L.simplexChainMaps where
  app Δ := ↾fun p : K.simplexChainMaps.obj Δ × (Δ[1] : SSet.{v}).obj Δ ↦
    prismSimplexChainMap φ ψ h h₀ hd p.1 (SSet.stdSimplex.objEquiv p.2).toOrderHom
  naturality _ _ θ := by
    ext p; refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
    exact (prismVal_map φ ψ h p.1 (SSet.stdSimplex.objEquiv p.2).toOrderHom
      θ.unop.toOrderHom J d).symm.trans (SimplexChainMap.map_val
        (prismSimplexChainMap φ ψ h h₀ hd p.1 (SSet.stdSimplex.objEquiv p.2).toOrderHom)
        θ.unop.toOrderHom J d).symm

/-- Propositional unfolding of `CochainComplex.simplexChainMapsPrism` on values. -/
theorem simplexChainMapsPrism_def {n : ℕ} (g : K.SimplexChainMap n) (τ : (Δ[1] : SSet.{v}) _⦋n⦌)
    (J : Finset (Fin (n + 1))) (d : ℤ) :
    ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g, τ)).val J d =
      if #(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 1) = 0 then (φ.f d).hom (g.val J d)
      else if #(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 1) = 1 then
        if hd_le : d ≤ -1 then
          (ψ.f d).hom (g.val J d) +
            (#(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 0) : ℤ).negOnePow •
              (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom (h (d + 1) (by omega)
                (g.val (J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 0) (d + 1)))
        else (ψ.f d).hom (g.val J d)
      else (ψ.f d).hom (g.val J d) := by rfl

/-- On the empty vertex subset, `CochainComplex.simplexChainMapsPrism` vanishes. -/
@[grind =]
theorem simplexChainMapsPrism_app_val_empty {n : ℕ} (g : K.SimplexChainMap n)
    (τ : (Δ[1] : SSet.{v}) _⦋n⦌) (d : ℤ) :
    ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g, τ)).val ∅ d = 0 :=
  prismVal_empty φ ψ h g (SSet.stdSimplex.objEquiv τ).toOrderHom d

/-- On a vertex subset `J` containing no vertices sent to `1` by `τ`,
`CochainComplex.simplexChainMapsPrism` acts as pushforward along `φ`. -/
@[grind =]
theorem simplexChainMapsPrism_app_val_of_empty {n : ℕ} (g : K.SimplexChainMap n)
    (τ : (Δ[1] : SSet.{v}) _⦋n⦌) {J : Finset (Fin (n + 1))}
    (hJ₁ : #(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 1) = 0) (d : ℤ) :
    ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g, τ)).val J d =
      (φ.f d).hom (g.val J d) := by
  rw [simplexChainMapsPrism_def, ite_eq_left hJ₁]

/-- On a vertex subset `J` containing a single vertex sent to `1` by `τ` and in degree `d ≤ -1`,
`CochainComplex.simplexChainMapsPrism` adds the signed homotopy term to the `ψ`-pushforward. -/
@[grind =]
theorem simplexChainMapsPrism_app_val_of_card_one {n : ℕ} (g : K.SimplexChainMap n)
    (τ : (Δ[1] : SSet.{v}) _⦋n⦌) {J : Finset (Fin (n + 1))}
    (hJ₁ : #(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 1) = 1)
    {d : ℤ} (hd_le : d ≤ -1) :
    ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g, τ)).val J d =
      (ψ.f d).hom (g.val J d) +
        (#(J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 0) : ℤ).negOnePow •
          (L.XIsoOfEq (Int.add_sub_cancel d 1)).hom (h (d + 1) (by omega)
            (g.val (J.filter fun j ↦ (SSet.stdSimplex.asOrderHom τ) j = 0) (d + 1))) := by
  rw [simplexChainMapsPrism_def, ite_eq_right (by omega), ite_eq_left hJ₁, dite_eq_left hd_le]

/-- Simplicial homotopy from `simplexChainMapsMap φ` to `simplexChainMapsMap ψ` induced by a
nonpositive cochain homotopy `(h^d)_{d ≤ 0}`. -/
noncomputable def simplexChainMapsHomotopyOfLeZero :
    SSet.Homotopy (simplexChainMapsMap φ) (simplexChainMapsMap ψ) :=
  SSet.Homotopy.mk' (simplexChainMapsPrism φ ψ h h₀ hd)
    (by
      ext ⟨m⟩ g; induction m using SimplexCategory.rec with | _ n =>
      let g' : K.SimplexChainMap n := g; let τ₀ : (Δ[1] : SSet.{v}) _⦋n⦌ := (SSet.ι₀.app _ g).2
      refine Eq.trans ?_ (simplexChainMapsMap_app_apply φ (op ⦋n⦌) g).symm
      refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
      change ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g', τ₀)).val J d =
        (g'.mapHom φ).val J d
      rw [SimplexChainMap.mapHom_val]
      have hτ0 : ∀ j : Fin (n + 1), (SSet.stdSimplex.asOrderHom τ₀) j = 0 := fun _ ↦ rfl
      rw [simplexChainMapsPrism_def, ite_eq_left]
      rw [card_eq_zero, filter_eq_empty_iff]; intro j _; simp [hτ0 j])
    (by
      ext ⟨m⟩ g; induction m using SimplexCategory.rec with | _ n =>
      let g' : K.SimplexChainMap n := g; let τ₁ : (Δ[1] : SSet.{v}) _⦋n⦌ := (SSet.ι₁.app _ g).2
      refine Eq.trans ?_ (simplexChainMapsMap_app_apply ψ (op ⦋n⦌) g).symm
      refine SimplexChainMap.ext (funext₂ fun J d ↦ ?_)
      change ((simplexChainMapsPrism φ ψ h h₀ hd).app (op ⦋n⦌) (g', τ₁)).val J d =
        (g'.mapHom ψ).val J d
      rw [SimplexChainMap.mapHom_val]
      have hτ1 : ∀ j : Fin (n + 1), (SSet.stdSimplex.asOrderHom τ₁) j = 1 := fun _ ↦ rfl
      rw [simplexChainMapsPrism_def]; rcases J.eq_empty_or_nonempty with rfl | hJne
      · rw [ite_eq_left (by rw [filter_empty, card_empty]), g'.val_empty', map_zero, map_zero]
      · rw [filter_true_of_mem fun j _ ↦ hτ1 j,
          filter_eq_empty_iff.2 fun j _ ↦ by simp [hτ1 j], ite_eq_right (card_ne_zero.2 hJne)]
        split_ifs with h1 hd_le
        · rw [g'.val_empty', map_zero, map_zero, smul_zero, add_zero]
        · rfl
        · rfl)

/-- The underlying cylinder morphism of `CochainComplex.simplexChainMapsHomotopyOfLeZero` is
`CochainComplex.simplexChainMapsPrism`. -/
@[simp, grind =]
theorem simplexChainMapsHomotopyOfLeZero_h :
    (simplexChainMapsHomotopyOfLeZero φ ψ h h₀ hd).h =
      simplexChainMapsPrism φ ψ h h₀ hd := by rfl

end WithHomotopyData

/-- Every global cochain homotopy `H : Homotopy φ ψ` in `CochainComplex (ModuleCat.{v} R) ℤ` induces
an explicit simplicial prism homotopy from `simplexChainMapsMap φ` to `simplexChainMapsMap ψ`. -/
noncomputable def simplexChainMapsHomotopy {φ ψ : K ⟶ L} (H : Homotopy φ ψ) :
    SSet.Homotopy (simplexChainMapsMap φ) (simplexChainMapsMap ψ) :=
  simplexChainMapsHomotopyOfLeZero φ ψ (fun d _ ↦ (H.hom d (d - 1)).hom)
    (fun x hx ↦ by
      have hc0 := H.comm 0
      rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (0 - 1) 0 by simp)] at hc0
      have hc := congr($(hc0).hom x)
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.comp_apply, hx, map_zero, zero_add] at hc
      exact sub_eq_of_eq_add hc)
    (fun d _ x ↦ by
      have hcd := H.comm d
      rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel d (d + 1) by simp),
        prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (d - 1) d by simp)] at hcd
      have hc := congr($(hcd).hom x)
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.comp_apply] at hc
      have hAux : ∀ {i' : ℤ} (e : i' = d) (f : K.X (d + 1) ⟶ L.X i'), f = H.hom (d + 1) i' →
          (L.XIsoOfEq e).hom (f.hom ((K.d d (d + 1)).hom x)) =
            (H.hom (d + 1) d).hom ((K.d d (d + 1)).hom x) := by rintro _ rfl _ rfl; simp
      rw [hAux (Int.add_sub_cancel d 1) _ rfl, add_comm ((L.d (d - 1) d).hom _)]
      exact sub_eq_of_eq_add hc)

end PrismHomotopy

end CochainComplex
