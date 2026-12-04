/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.EquivariantMackeySpectra
public import Mathlib.Data.ZMod.Basic

/-!
# Burnside Tambara Functor of the Cyclic Group of Order Two

This module constructs the Burnside commutative Green functor and Burnside Tambara functor
$\underline{A}(C_2)$ on the cyclic group $C_2 = \mathbb{Z}/2\mathbb{Z}$ in table-of-marks
coordinates under standard Lean axioms, and proves the fundamental ring, restriction, transfer,
and multiplicative norm identities:

- $[C_2]^2 = 2[C_2]$ and $[C_2] \ne 0$ in $\underline{A}(C_2)(C_2)$,
- $\mathrm{res}_e^{C_2}([C_2]) = 2 \cdot 1_e$, $\mathrm{tr}_e^{C_2}(1_e) = [C_2]$, and
  $\mathrm{res}_e^{C_2} \circ \mathrm{tr}_e^{C_2} = 2 \cdot \mathrm{id}$,
- $N_e^{C_2}(n \cdot 1_e) = n \cdot 1_{C_2} + \frac{n(n - 1)}{2}[C_2]$ for all $n \in \mathbb{Z}$.

## Main definitions

- `PaperLib.AlgebraicTopology.Equivariant.burnsideC2Submodule`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideCommGreenC2`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideC2TopOne`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideC2TopFree`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideC2BotOne`

## Main results

- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_mul_topFree`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_topFree_ne_zero`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_res_topFree`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_tr_botOne`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_res_tr`
- `PaperLib.AlgebraicTopology.Equivariant.burnsideTambaraC2_norm_botOne`

## References

- D. Tambara (1993), *On multiplicative transfer*, Comm. Algebra 21 (1993), 1393–1420,
  doi:10.1080/00927879308824627.
- J. P. May et al. (1996), *Equivariant Homotopy and Cohomology Theory*, CBMS Reg. Conf. Ser.
  Math. 91, Amer. Math. Soc., 1996, doi:10.1090/cbms/091.
-/

public section

noncomputable section

open _root_.AlgebraicTopology (map_conj_inf_map_conj_inv_eq)

namespace PaperLib.AlgebraicTopology.Equivariant

private lemma burnsideC2_card_top : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma burnsideC2_subgroup_eq_bot_or_top (H : Subgroup (Multiplicative (ZMod 2))) :
    H = ⊥ ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ 2 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using Subgroup.card_subgroup_dvd_card H
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inl (Subgroup.card_eq_one.mp h1)
  · exact Or.inr (Subgroup.eq_top_of_card_eq H (by
      rw [h2, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]))

private lemma burnsideC2_card_bot : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 :=
  Subgroup.card_bot

private lemma burnsideC2_bot_lt_top : (⊥ : Subgroup (Multiplicative (ZMod 2))) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro h
  have hc := congrArg (fun S : Subgroup (Multiplicative (ZMod 2)) ↦ Nat.card S) h
  rw [burnsideC2_card_bot, burnsideC2_card_top] at hc; omega

private lemma burnsideC2_card_eq_iff (K H : Subgroup (Multiplicative (ZMod 2))) :
    Nat.card K = Nat.card H ↔ K = H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
    rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl <;>
    first | rfl | (rw [burnsideC2_card_bot, burnsideC2_card_top] at h; omega)

private lemma burnsideC2_relIndex_bot_top :
    (⊥ : Subgroup (Multiplicative (ZMod 2))).relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Table-of-marks submodule realizing $\underline{A}(C_2)(H) \subseteq \mathbb{Z} \times
\mathbb{Z}$ for each subgroup $H \le C_2$: when $|H| = 1$ ($H = \perp$) we take $\{(m_e, 0)\}$,
and when $|H| \ne 1$ ($H = C_2$) we take $\{(m_e, m_{C_2}) \mid 2 \mid m_e - m_{C_2}\}$. -/
def burnsideC2Submodule (H : Subgroup (Multiplicative (ZMod 2))) : Submodule ℤ (ℤ × ℤ) where
  carrier := {p | if Nat.card H = 1 then p.2 = 0 else (2 : ℤ) ∣ p.1 - p.2}
  zero_mem' := by split_ifs <;> simp
  add_mem' {x y} hx hy := by
    dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
    split_ifs with hH <;> simp only [hH, ↓reduceIte] at hx hy
    · change x.2 + y.2 = 0; rw [hx, hy, add_zero]
    · rw [show (x + y).1 - (x + y).2 = (x.1 - x.2) + (y.1 - y.2) from by
        change (x.1 + y.1) - (x.2 + y.2) = _; ring]
      exact dvd_add hx hy
  smul_mem' c {x} hx := by
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    split_ifs with hH <;> simp only [hH, ↓reduceIte] at hx
    · change c * x.2 = 0; rw [hx, mul_zero]
    · rw [show (c • x).1 - (c • x).2 = c * (x.1 - x.2) from by
        change c * x.1 - c * x.2 = _; ring]
      exact dvd_mul_of_dvd_right hx c

private lemma mem_burnsideC2Submodule_of_card_one {H : Subgroup (Multiplicative (ZMod 2))}
    (hH : Nat.card H = 1) {p : ℤ × ℤ} : p ∈ burnsideC2Submodule H ↔ p.2 = 0 := by
  simp [burnsideC2Submodule, hH]

private lemma mem_burnsideC2Submodule_of_card_ne_one {H : Subgroup (Multiplicative (ZMod 2))}
    (hH : Nat.card H ≠ 1) {p : ℤ × ℤ} : p ∈ burnsideC2Submodule H ↔ (2 : ℤ) ∣ p.1 - p.2 := by
  simp [burnsideC2Submodule, hH]

private lemma mem_burnsideC2Submodule_bot {p : ℤ × ℤ} :
    p ∈ burnsideC2Submodule ⊥ ↔ p.2 = 0 :=
  mem_burnsideC2Submodule_of_card_one burnsideC2_card_bot

private lemma mem_burnsideC2Submodule_top {p : ℤ × ℤ} :
    p ∈ burnsideC2Submodule ⊤ ↔ (2 : ℤ) ∣ p.1 - p.2 :=
  mem_burnsideC2Submodule_of_card_ne_one (by rw [burnsideC2_card_top]; decide)

private def burnsideC2Res (K H : Subgroup (Multiplicative (ZMod 2))) (h : K ≤ H) :
    burnsideC2Submodule H →ₗ[ℤ] burnsideC2Submodule K where
  toFun x := ⟨if Nat.card K = 1 then (x.1.1, 0) else x.1, by
    by_cases hK : Nat.card K = 1
    · simp [burnsideC2Submodule, hK]
    · rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl
      · exact absurd burnsideC2_card_bot hK
      · obtain rfl : H = ⊤ := top_unique h; simp only [hK, ↓reduceIte]; exact x.2⟩
  map_add' _ _ := by ext : 1; split_ifs <;> rfl
  map_smul' c x := by
    ext : 1; split_ifs with hK
    · change (c * x.1.1, (0 : ℤ)) = (c * x.1.1, c * 0); rw [mul_zero]
    · rfl

private def burnsideC2Tr (K H : Subgroup (Multiplicative (ZMod 2))) (h : K ≤ H) :
    burnsideC2Submodule K →ₗ[ℤ] burnsideC2Submodule H where
  toFun x := ⟨if Nat.card K = Nat.card H then x.1 else (2 * x.1.1, 0), by
    by_cases hEq : Nat.card K = Nat.card H
    · obtain rfl : K = H := (burnsideC2_card_eq_iff K H).mp hEq
      simp only [↓reduceIte]; exact x.2
    · have hH : Nat.card H ≠ 1 := fun hH1 ↦ by
        obtain rfl : H = ⊥ := Subgroup.card_eq_one.mp hH1
        obtain rfl : K = ⊥ := le_bot_iff.mp h; exact hEq rfl
      simp only [hEq, ↓reduceIte]; rw [mem_burnsideC2Submodule_of_card_ne_one hH]
      exact ⟨x.1.1, by ring⟩⟩
  map_add' x y := by ext : 1; split_ifs <;> [rfl; (simp [Prod.ext_iff]; ring)]
  map_smul' c x := by ext : 1; split_ifs <;> [rfl; (simp [Prod.ext_iff]; ring)]

private def burnsideC2One (H : Subgroup (Multiplicative (ZMod 2))) : burnsideC2Submodule H :=
  ⟨if Nat.card H = 1 then (1, 0) else (1, 1), by
    by_cases hH : Nat.card H = 1 <;> simp [burnsideC2Submodule, hH]⟩

private def burnsideC2Mul (H : Subgroup (Multiplicative (ZMod 2))) :
    burnsideC2Submodule H →ₗ[ℤ] burnsideC2Submodule H →ₗ[ℤ] burnsideC2Submodule H :=
  LinearMap.mk₂ ℤ
    (fun x y ↦ ⟨x.1 * y.1, by
      by_cases hH : Nat.card H = 1
      · have hx : x.1.2 = 0 := (mem_burnsideC2Submodule_of_card_one hH).mp x.2
        rw [mem_burnsideC2Submodule_of_card_one hH]
        change x.1.2 * y.1.2 = 0; rw [hx, zero_mul]
      · obtain ⟨k₁, hk₁⟩ := (mem_burnsideC2Submodule_of_card_ne_one hH).mp x.2
        obtain ⟨k₂, hk₂⟩ := (mem_burnsideC2Submodule_of_card_ne_one hH).mp y.2
        rw [mem_burnsideC2Submodule_of_card_ne_one hH]; refine ⟨k₁ * y.1.1 + x.1.2 * k₂, ?_⟩
        change x.1.1 * y.1.1 - x.1.2 * y.1.2 = 2 * (k₁ * y.1.1 + x.1.2 * k₂)
        linear_combination y.1.1 * hk₁ + x.1.2 * hk₂⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

private lemma burnsideC2_conj_eq_self (H : Subgroup (Multiplicative (ZMod 2)))
    (g : Multiplicative (ZMod 2)) : H.map (MulAut.conj g).toMonoidHom = H := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, mul_comm g y, mul_assoc, mul_inv_cancel, mul_one],
    fun hx ↦ ⟨x, hx, by rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]⟩⟩

@[simp] private lemma burnsideC2_conj_eq_self_simp (H : Subgroup (Multiplicative (ZMod 2)))
    (g : Multiplicative (ZMod 2)) :
    H.map (MulAut.conj g : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) = H :=
  burnsideC2_conj_eq_self H g

@[simp] private lemma burnsideC2Res_coe (K H : Subgroup (Multiplicative (ZMod 2))) (h : K ≤ H)
    (x : burnsideC2Submodule H) :
    (burnsideC2Res K H h x : ℤ × ℤ) = if Nat.card K = 1 then (x.1.1, 0) else x.1 := rfl

@[simp] private lemma burnsideC2Tr_coe (K H : Subgroup (Multiplicative (ZMod 2))) (h : K ≤ H)
    (x : burnsideC2Submodule K) :
    (burnsideC2Tr K H h x : ℤ × ℤ) =
      if Nat.card K = Nat.card H then x.1 else (2 * x.1.1, 0) := rfl

@[simp] private lemma burnsideC2One_coe (H : Subgroup (Multiplicative (ZMod 2))) :
    (burnsideC2One H : ℤ × ℤ) = if Nat.card H = 1 then (1, 0) else (1, 1) := rfl

@[simp] private lemma burnsideC2Mul_coe (H : Subgroup (Multiplicative (ZMod 2)))
    (x y : burnsideC2Submodule H) : (burnsideC2Mul H x y : ℤ × ℤ) = x.1 * y.1 := rfl

private lemma burnsideC2_doubleCoset_natCard_eq_one_of_ne_bot
    {A B C : Subgroup (Multiplicative (ZMod 2))} (hAC : A ≤ C) (hBC : B ≤ C)
    (hnot : ¬ (A = ⊥ ∧ B = ⊥ ∧ C = ⊤)) :
    Nat.card (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C)) = 1 := by
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C))
  have hsum := PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.relIndex_doubleCoset_sum
    (H := A) hBC
  rw [finsum_eq_sum_of_fintype] at hsum; simp only [burnsideC2_conj_eq_self] at hsum
  rcases burnsideC2_subgroup_eq_bot_or_top C with rfl | rfl
  · obtain rfl : A = ⊥ := le_bot_iff.mp hAC; obtain rfl : B = ⊥ := le_bot_iff.mp hBC
    simpa [← Nat.card_eq_fintype_card] using hsum.symm
  · rcases burnsideC2_subgroup_eq_bot_or_top A with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top B with rfl | rfl
    · exact False.elim (hnot ⟨rfl, rfl, rfl⟩)
    · simp only [top_inf_eq, burnsideC2_relIndex_bot_top, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul] at hsum; omega
    · simp only [bot_inf_eq, Subgroup.relIndex_self, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one] at hsum; exact hsum.symm
    · simp only [top_inf_eq, Subgroup.relIndex_self, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one] at hsum; exact hsum.symm

private def burnsideC2Conj (H K : Subgroup (Multiplicative (ZMod 2)))
    (g : Multiplicative (ZMod 2)) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    burnsideC2Submodule H →ₗ[ℤ] burnsideC2Submodule K where
  toFun x := ⟨x.1, by
    obtain rfl : K = H := ((burnsideC2_conj_eq_self H g).symm.trans h).symm; exact x.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] private lemma burnsideC2Conj_coe (H K : Subgroup (Multiplicative (ZMod 2)))
    (g : Multiplicative (ZMod 2)) (h : H.map (MulAut.conj g).toMonoidHom = K)
    (x : burnsideC2Submodule H) : (burnsideC2Conj H K g h x : ℤ × ℤ) = x.1 := rfl

/-- **Burnside Commutative Green Functor $\underline{A}(C_2)$** on $C_2 = \mathbb{Z}/2\mathbb{Z}$
in table-of-marks coordinates. -/
def burnsideCommGreenC2 :
    PaperLib.AlgebraicTopology.EquivariantMackey.CommGreenFunctor.{0, 0, 0} ℤ
      (Multiplicative (ZMod 2)) where
  obj H := burnsideC2Submodule H
  res {K H} h := burnsideC2Res K H h; tr {K H} h := burnsideC2Tr K H h
  conj {H K} g h := burnsideC2Conj H K g h
  res_refl H := by
    ext ⟨p, hp⟩ : 2; by_cases hH : Nat.card H = 1
    · simp [hH, Prod.ext_iff, (mem_burnsideC2Submodule_of_card_one hH).mp hp]
    · simp [hH]
  res_comp {J K H} _ _ := by
    ext ⟨_, _⟩ : 2; rcases burnsideC2_subgroup_eq_bot_or_top J with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
    all_goals first | (exfalso; exact burnsideC2_bot_lt_top.not_ge ‹_›) | simp
  tr_refl _ := by ext _ : 2; simp
  tr_comp {J K H} _ _ := by
    ext ⟨_, _⟩ : 2; rcases burnsideC2_subgroup_eq_bot_or_top J with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
    all_goals first | (exfalso; exact burnsideC2_bot_lt_top.not_ge ‹_›) | simp
  conj_one _ _ := by ext : 2; rfl
  conj_mul _ _ _ _ _ := by ext : 2; rfl
  conj_mem _ _ := by ext : 2; rfl
  conj_res {K H K' H'} g _ hK hH _ := by
    obtain rfl : K' = K := ((burnsideC2_conj_eq_self K g).symm.trans hK).symm
    obtain rfl : H' = H := ((burnsideC2_conj_eq_self H g).symm.trans hH).symm; ext : 2; simp
  conj_tr {K H K' H'} g _ hK hH _ := by
    obtain rfl : K' = K := ((burnsideC2_conj_eq_self K g).symm.trans hK).symm
    obtain rfl : H' = H := ((burnsideC2_conj_eq_self H g).symm.trans hH).symm; ext : 2; simp
  mackey {A B C} hAC hBC := by
    let Q := DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C)
    let _ := Fintype.ofFinite Q; ext ⟨p, hp⟩ : 2
    by_cases hSpecial : A = ⊥ ∧ B = ⊥ ∧ C = ⊤
    · rcases hSpecial with ⟨rfl, rfl, rfl⟩
      have hsumIdx :=
        PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.relIndex_doubleCoset_sum
          (H := (⊥ : Subgroup (Multiplicative (ZMod 2)))) (le_top : (⊥ : Subgroup _) ≤ ⊤)
      rw [finsum_eq_sum_of_fintype] at hsumIdx ⊢
      simp only [bot_inf_eq, Subgroup.relIndex_self, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one, burnsideC2_relIndex_bot_top] at hsumIdx
      have hterm : ∀ q : Q, ((((burnsideC2Tr (⊥ ⊓ _) ⊥ inf_le_left).comp
          ((burnsideC2Conj _ _ ((Quotient.out q : (⊤ : Subgroup _)) : _)
            (map_conj_inf_map_conj_inv_eq ⊥ ⊥ _)).comp
            (burnsideC2Res _ ⊥ inf_le_left)))
            (⟨p, hp⟩ : burnsideC2Submodule ⊥) : burnsideC2Submodule ⊥) : ℤ × ℤ) = (p.1, 0) := by
        intro _; simp only [LinearMap.comp_apply]
        rw [burnsideC2Tr_coe, burnsideC2Conj_coe, burnsideC2Res_coe]; simp
      rw [LinearMap.sum_apply, Submodule.coe_sum]
      simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← hsumIdx]
      simp
    · have hcardQ : Fintype.card Q = 1 := Nat.card_eq_fintype_card.symm.trans
        (burnsideC2_doubleCoset_natCard_eq_one_of_ne_bot hAC hBC hSpecial)
      obtain ⟨q₀, hq₀⟩ := Fintype.card_eq_one_iff.mp hcardQ
      have huniv : (Finset.univ : Finset Q) = {q₀} := by ext q; simp [hq₀ q]
      rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, huniv, Finset.sum_singleton]
      simp only [LinearMap.comp_apply]; rw [burnsideC2Res_coe, burnsideC2Tr_coe,
        burnsideC2Tr_coe, burnsideC2Conj_coe, burnsideC2Res_coe]
      rcases burnsideC2_subgroup_eq_bot_or_top C with rfl | rfl
      · obtain rfl : A = ⊥ := le_bot_iff.mp hAC; obtain rfl : B = ⊥ := le_bot_iff.mp hBC; simp
      · rcases burnsideC2_subgroup_eq_bot_or_top A with rfl | rfl <;>
          rcases burnsideC2_subgroup_eq_bot_or_top B with rfl | rfl
        · exact False.elim (hSpecial ⟨rfl, rfl, rfl⟩)
        all_goals simp
  one := burnsideC2One; mul := burnsideC2Mul
  one_mul H x := by
    ext : 1; change (burnsideC2One H).1 * x.1 = x.1; rw [burnsideC2One_coe]; split_ifs with hH
    · exact Prod.ext (one_mul _)
        ((zero_mul _).trans ((mem_burnsideC2Submodule_of_card_one hH).mp x.2).symm)
    · exact Prod.ext (one_mul _) (one_mul _)
  mul_one H x := by
    ext : 1; change x.1 * (burnsideC2One H).1 = x.1; rw [burnsideC2One_coe]; split_ifs with hH
    · exact Prod.ext (mul_one _)
        ((mul_zero _).trans ((mem_burnsideC2Submodule_of_card_one hH).mp x.2).symm)
    · exact Prod.ext (mul_one _) (mul_one _)
  mul_assoc _ x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  res_map_one {K H} h := by
    ext : 1; rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl <;>
      first | exact absurd h burnsideC2_bot_lt_top.not_ge | simp
  res_map_mul {K _} _ _ _ := by ext : 1; by_cases hK : Nat.card K = 1 <;> simp [hK]
  conj_map_one {H K} g h := by
    obtain rfl : K = H := ((burnsideC2_conj_eq_self H g).symm.trans h).symm; rfl
  conj_map_mul _ _ _ _ := rfl
  tr_mul_res {K H} h x y := by
    ext : 1; rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
    all_goals first | exact absurd h burnsideC2_bot_lt_top.not_ge |
      simp [Prod.ext_iff, mem_burnsideC2Submodule_bot.mp y.2] | (simp [Prod.ext_iff]; ring) | simp
  tr_res_mul {K H} h x y := by
    ext : 1; rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
    all_goals first | exact absurd h burnsideC2_bot_lt_top.not_ge |
      simp [Prod.ext_iff, mem_burnsideC2Submodule_bot.mp y.2] | (simp [Prod.ext_iff]; ring) | simp
  mul_comm _ x y := Subtype.ext (mul_comm x.1 y.1)

private lemma burnsideGreen_ext {H : Subgroup (Multiplicative (ZMod 2))}
    {x y : burnsideCommGreenC2.obj H}
    (h : (x : burnsideC2Submodule H).1 = (y : burnsideC2Submodule H).1) : x = y := Subtype.ext h

private def burnsideC2Norm {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H)
    (x : burnsideC2Submodule K) : burnsideC2Submodule H :=
  ⟨if Nat.card K = Nat.card H then x.1 else (x.1.1 ^ 2, x.1.1), by
    by_cases hEq : Nat.card K = Nat.card H
    · obtain rfl : K = H := (burnsideC2_card_eq_iff K H).mp hEq
      simp only [↓reduceIte]; exact x.2
    · have hH : Nat.card H ≠ 1 := fun hH1 ↦ by
        obtain rfl : H = ⊥ := Subgroup.card_eq_one.mp hH1
        obtain rfl : K = ⊥ := le_bot_iff.mp h; exact hEq rfl
      simp only [hEq, ↓reduceIte]; rw [mem_burnsideC2Submodule_of_card_ne_one hH]
      rcases Int.even_or_odd x.1.1 with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
        [exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩; exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩]⟩

@[simp] private lemma burnsideC2Norm_coe {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H)
    (x : burnsideC2Submodule K) :
    (burnsideC2Norm h x : ℤ × ℤ) =
      if Nat.card K = Nat.card H then x.1 else (x.1.1 ^ 2, x.1.1) := rfl

private lemma burnsideC2_relIndex_eq (K H : Subgroup (Multiplicative (ZMod 2))) (h : K ≤ H) :
    K.relIndex H = if Nat.card K = Nat.card H then 1 else 2 := by
  rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
    rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
  · simp
  · rw [burnsideC2_relIndex_bot_top]; simp
  · exfalso; exact burnsideC2_bot_lt_top.not_ge h
  · simp

private def c2FstAddHom (H : Subgroup (Multiplicative (ZMod 2))) :
    burnsideCommGreenC2.obj H →+ ℤ where
  toFun x := (x : burnsideC2Submodule H).1.1; map_zero' := rfl; map_add' _ _ := rfl

private lemma c2Fst_finprod {Q : Type} [Fintype Q] (L : Subgroup (Multiplicative (ZMod 2)))
    (f : Q → burnsideCommGreenC2.obj L) :
    let _ := (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid
    ((∏ᶠ q : Q, f q : burnsideCommGreenC2.obj L) : burnsideC2Submodule L).1.1 =
      ∏ q : Q, (f q : burnsideC2Submodule L).1.1 := by
  let _ : CommRing (burnsideCommGreenC2.obj L) := burnsideCommGreenC2.commRingOfIntObj L
  let π₁ : burnsideCommGreenC2.obj L →* ℤ :=
    { toFun := fun x ↦ (x : burnsideC2Submodule L).1.1
      map_one' := by
        rcases burnsideC2_subgroup_eq_bot_or_top L with rfl | rfl <;>
          change (burnsideC2One _ : ℤ × ℤ).1 = 1 <;> simp
      map_mul' := fun _ _ ↦ rfl }
  exact (map_finprod π₁ (Set.toFinite _)).trans (finprod_eq_prod_of_fintype _)

private lemma finprod_const_of_card_one {Q M : Type} [CommMonoid M] (hcard : Nat.card Q = 1)
    (f : Q → M) (c : M) (hc : ∀ q, f q = c) : (∏ᶠ q : Q, f q) = c := by
  let _ := Nat.finite_of_card_ne_zero (hcard ▸ Nat.one_ne_zero); let _ := Fintype.ofFinite Q
  obtain ⟨q₀, hq₀⟩ := Fintype.card_eq_one_iff.mp (Nat.card_eq_fintype_card.symm.trans hcard)
  exact (finprod_eq_single f q₀ fun q hq ↦ absurd (hq₀ q) hq).trans (hc q₀)

private lemma c2Fst_tr {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H)
    (x : burnsideC2Submodule K) :
    (burnsideC2Tr K H h x : ℤ × ℤ).1 = K.relIndex H • x.1.1 := by
  rw [burnsideC2Tr_coe, burnsideC2_relIndex_eq K H h]; split_ifs <;> simp

private lemma c2Fst_norm {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H)
    (x : burnsideC2Submodule K) :
    (burnsideC2Norm h x : ℤ × ℤ).1 = x.1.1 ^ K.relIndex H := by
  rw [burnsideC2Norm_coe, burnsideC2_relIndex_eq K H h]; split_ifs <;> simp

private lemma c2Snd_norm {K H : Subgroup (Multiplicative (ZMod 2))} (_h : K ≤ H)
    (hH : Nat.card H ≠ 1) (x : burnsideC2Submodule K) :
    (burnsideC2Norm _h x : ℤ × ℤ).2 = if Nat.card K = 1 then x.1.1 else x.1.2 := by
  rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
  · exact absurd burnsideC2_card_bot hH
  · rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;> simp [burnsideC2Norm_coe]

private lemma burnsideC2_conj_res_fst {K L : Subgroup (Multiplicative (ZMod 2))}
    (s : Multiplicative (ZMod 2)) (z : burnsideC2Submodule K) :
    (burnsideC2Conj (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom)
      (L ⊓ K.map (MulAut.conj s).toMonoidHom) s
      (map_conj_inf_map_conj_inv_eq K L s)
      (burnsideC2Res (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom) K inf_le_left z) : ℤ × ℤ).1 =
      z.1.1 := by rw [burnsideC2Conj_coe, burnsideC2Res_coe]; split_ifs <;> rfl

private noncomputable def c2OrbTerm {K H : Subgroup (Multiplicative (ZMod 2))}
    (x y : burnsideC2Submodule K) [MulAction ↥H ((↥H ⧸ K.subgroupOf H) → Bool)]
    (O : _root_.Quotient (MulAction.orbitRel ↥H ((↥H ⧸ K.subgroupOf H) → Bool))) :
    burnsideCommGreenC2.obj H :=
  let φ : (↥H ⧸ K.subgroupOf H) → Bool := Quotient.out O
  let L : Subgroup (Multiplicative (ZMod 2)) := (MulAction.stabilizer ↥H φ).map H.subtype
  burnsideC2Tr L H (Subgroup.map_subtype_le (MulAction.stabilizer ↥H φ))
    (@finprod (burnsideCommGreenC2.obj L)
      (DoubleCoset.Quotient (L.subgroupOf H : Set H) (K.subgroupOf H))
      (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid fun D ↦
        let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
        burnsideC2Norm inf_le_left (burnsideCommGreenC2.conj s
          (map_conj_inf_map_conj_inv_eq K L s)
          (burnsideCommGreenC2.res inf_le_left
            (if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y))))

private lemma burnsideC2_tr_const_orbit {K H : Subgroup (Multiplicative (ZMod 2))} (hHK : K ≤ H)
    (x y : burnsideC2Submodule K) (b : Bool) :
    let _ := PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction K H
    c2OrbTerm x y (Quotient.mk (MulAction.orbitRel ↥H ((↥H ⧸ K.subgroupOf H) → Bool))
      (fun _ ↦ b)) = burnsideC2Norm hHK (if b then x else y) := by
  dsimp only; classical
  let _ := PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction K H
  let φ0 : (↥H ⧸ K.subgroupOf H) → Bool := fun _ ↦ b
  let O := Quotient.mk (MulAction.orbitRel ↥H ((↥H ⧸ K.subgroupOf H) → Bool)) φ0
  let φ : (↥H ⧸ K.subgroupOf H) → Bool := Quotient.out O
  let L : Subgroup (Multiplicative (ZMod 2)) := (MulAction.stabilizer ↥H φ).map H.subtype
  have hout : φ = φ0 := by
    rcases Quotient.exact (Quotient.out_eq O) with ⟨_, hh⟩
    exact funext fun q ↦ (congrFun hh q).symm
  have hL : L = H := by
    dsimp only [L]
    rw [hout, show MulAction.stabilizer ↥H φ0 = ⊤ from top_unique fun _ _ ↦ rfl,
      Subgroup.map_top, H.range_subtype]
  have hLH : L ≤ H := Subgroup.map_subtype_le (MulAction.stabilizer ↥H φ)
  have hcardDC : Nat.card (DoubleCoset.Quotient (L.subgroupOf H : Set H) (K.subgroupOf H)) = 1 :=
    burnsideC2_doubleCoset_natCard_eq_one_of_ne_bot hHK hLH
      fun ⟨_, hLb, hHt⟩ ↦ (bot_ne_top : (⊥ : Subgroup _) ≠ ⊤) (hLb.symm.trans (hL.trans hHt))
  let _ : CommRing (burnsideCommGreenC2.obj L) := burnsideCommGreenC2.commRingOfIntObj L
  let QDC := DoubleCoset.Quotient (L.subgroupOf H : Set H) (K.subgroupOf H)
  let f : QDC → burnsideCommGreenC2.obj L := fun D ↦
    let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
    burnsideC2Norm inf_le_left (burnsideCommGreenC2.conj s
      (map_conj_inf_map_conj_inv_eq K L s)
      (burnsideCommGreenC2.res inf_le_left
        (if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y)))
  have hfp : @finprod (burnsideCommGreenC2.obj L) QDC
      (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid f =
      burnsideC2Norm (hL ▸ hHK) (if b then x else y) := by
    refine finprod_const_of_card_one hcardDC f _ fun D ↦ ?_; apply burnsideGreen_ext
    let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
    change (burnsideC2Norm inf_le_left (burnsideC2Conj (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom)
      (L ⊓ K.map (MulAut.conj s).toMonoidHom) s
      (map_conj_inf_map_conj_inv_eq K L s)
      (burnsideC2Res (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom) K inf_le_left
        (if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y))) : ℤ × ℤ) =
      (burnsideC2Norm (hL ▸ hHK) (if b then x else y) : ℤ × ℤ)
    rw [burnsideC2Norm_coe, burnsideC2Conj_coe, burnsideC2Res_coe, burnsideC2Norm_coe, hout]
    rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl
    · cases b <;> simp [hL, φ0, Prod.ext_iff,
        mem_burnsideC2Submodule_bot.mp x.2, mem_burnsideC2Submodule_bot.mp y.2]
    · simp [hL, φ0]
    · exact absurd hHK burnsideC2_bot_lt_top.not_ge
    · simp [hL, φ0]
  have hterm : c2OrbTerm x y O = burnsideC2Tr L H hLH
      (@finprod (burnsideCommGreenC2.obj L) QDC
        (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid f) := rfl
  rw [hterm, hfp]; apply burnsideGreen_ext
  change (burnsideC2Tr L H hLH (burnsideC2Norm (hL ▸ hHK) (if b then x else y)) : ℤ × ℤ) = _
  rw [burnsideC2Tr_coe, ite_eq_left_iff.mpr fun hne ↦ absurd (hL ▸ rfl) hne, burnsideC2Norm_coe,
    burnsideC2Norm_coe]
  simp [hL]

private lemma burnsideC2_norm_add_proof {K H : Subgroup (Multiplicative (ZMod 2))} (hHK : K ≤ H)
    (x y : burnsideCommGreenC2.obj K)
    [instK : AddCommMonoid (burnsideCommGreenC2.obj K)]
    [instH : AddCommMonoid (burnsideCommGreenC2.obj H)]
    [instA : MulAction ↥H ((↥H ⧸ K.subgroupOf H) → Bool)]
    (heqK : instK = burnsideCommGreenC2.toMackeyFunctor.addCommMonoid K)
    (heqH : instH = burnsideCommGreenC2.toMackeyFunctor.addCommMonoid H)
    (heqA : instA = PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction K H) :
    burnsideC2Norm hHK (x + y) = ∑ᶠ O, c2OrbTerm x y O := by
  subst heqK heqH heqA; classical
  let _ := burnsideCommGreenC2.toMackeyFunctor.addCommMonoid K
  let _ := burnsideCommGreenC2.toMackeyFunctor.addCommMonoid H
  let _ := PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction K H
  let xS : burnsideC2Submodule K := x; let yS : burnsideC2Submodule K := y
  let Q := ↥H ⧸ K.subgroupOf H; let Orb := _root_.Quotient (MulAction.orbitRel ↥H (Q → Bool))
  let _ := Fintype.ofFinite Orb
  let lhs : burnsideC2Submodule H := burnsideC2Norm hHK (x + y)
  let rhs : burnsideC2Submodule H := ∑ᶠ O : Orb, c2OrbTerm x y O
  have hfst : lhs.1.1 = rhs.1.1 := by
    let constT := PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.const
      (Multiplicative (ZMod 2)) ℤ
    have hconst := constT.norm_add hHK xS.1.1 yS.1.1
    change (burnsideC2Norm hHK (xS + yS) : ℤ × ℤ).1 =
      c2FstAddHom H (∑ᶠ O : Orb, c2OrbTerm x y O)
    rw [c2Fst_norm hHK, map_finsum (c2FstAddHom H) (Set.toFinite _)]
    change (xS.1.1 + yS.1.1) ^ K.relIndex H = _
    refine hconst.trans (finsum_congr fun O ↦ ?_)
    dsimp only; let φ : Q → Bool := Quotient.out O
    let L : Subgroup (Multiplicative (ZMod 2)) := (MulAction.stabilizer ↥H φ).map H.subtype
    let hLH : L ≤ H := Subgroup.map_subtype_le (MulAction.stabilizer ↥H φ)
    let QDC := DoubleCoset.Quotient (L.subgroupOf H : Set H) (K.subgroupOf H)
    let _ := Fintype.ofFinite QDC
    let fB : QDC → burnsideCommGreenC2.obj L := fun D ↦
      let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
      burnsideC2Norm inf_le_left (burnsideCommGreenC2.conj s
        (map_conj_inf_map_conj_inv_eq K L s)
        (burnsideCommGreenC2.res inf_le_left
          (if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y)))
    have hrhs : c2FstAddHom H (c2OrbTerm x y O) =
        L.relIndex H • ∏ D : QDC, (fB D : burnsideC2Submodule L).1.1 := by
      let pB : burnsideC2Submodule L := @finprod (burnsideCommGreenC2.obj L) QDC
        (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid fB
      have hterm : c2OrbTerm x y O = burnsideC2Tr L H hLH pB := rfl
      change ((c2OrbTerm x y O : burnsideCommGreenC2.obj H) : burnsideC2Submodule H).1.1 = _
      rw [hterm]
      exact (c2Fst_tr hLH pB).trans (congrArg (L.relIndex H • ·) (c2Fst_finprod L fB))
    have hfB : ∀ D : QDC, (fB D : burnsideC2Submodule L).1.1 =
        (if φ (QuotientGroup.mk (Quotient.out D : H)) then xS.1.1 else yS.1.1) ^
          (L ⊓ K.map (MulAut.conj ((Quotient.out D : H) :
            Multiplicative (ZMod 2))).toMonoidHom).relIndex L := fun D ↦ by
      let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
      let xD : burnsideC2Submodule K :=
        if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y
      have hsub : (fB D : burnsideC2Submodule L) = burnsideC2Norm inf_le_left
          (burnsideC2Conj (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom)
            (L ⊓ K.map (MulAut.conj s).toMonoidHom) s
            (map_conj_inf_map_conj_inv_eq K L s)
            (burnsideC2Res (K ⊓ L.map (MulAut.conj s⁻¹).toMonoidHom) K inf_le_left xD)) := rfl
      rw [hsub, c2Fst_norm, burnsideC2_conj_res_fst (L := L) s]
      by_cases hc : φ (QuotientGroup.mk (Quotient.out D : H)) <;> simp [hc, xD, xS, yS, s]
    let Rconst : CommMonoid ℤ := (constT.commRingOfIntObj L).toCommMonoid
    let eConst : @MulEquiv ℤ ℤ Rconst.toMul Int.instCommMonoid.toMul :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl }
    let fZ : QDC → ℤ := fun D ↦
      (if φ (QuotientGroup.mk (Quotient.out D : H)) then xS.1.1 else yS.1.1) ^
        (L ⊓ K.map (MulAut.conj ((Quotient.out D : H) :
          Multiplicative (ZMod 2))).toMonoidHom).relIndex L
    have hconstFP : @finprod ℤ QDC Rconst fZ = ∏ D : QDC, fZ D :=
      (@MulEquiv.map_finprod ℤ ℤ QDC Rconst Int.instCommMonoid eConst fZ).trans
        (@finprod_eq_prod_of_fintype _ _ Int.instCommMonoid _ fun D ↦ eConst (fZ D))
    change (L.relIndex H • @finprod ℤ QDC Rconst fZ : ℤ) = c2FstAddHom H (c2OrbTerm x y O)
    rw [hconstFP, hrhs]
    exact congrArg (L.relIndex H • ·) (Finset.prod_congr rfl fun D _ ↦ (hfB D).symm)
  have hsnd : lhs.1.2 = rhs.1.2 := by
    by_cases hH : Nat.card H = 1
    · exact ((mem_burnsideC2Submodule_of_card_one hH).mp lhs.2).trans
        ((mem_burnsideC2Submodule_of_card_one hH).mp rhs.2).symm
    · let c2Snd : burnsideCommGreenC2.obj H →+ ℤ :=
        { toFun := fun z ↦ (z : burnsideC2Submodule H).1.2, map_zero' := rfl,
          map_add' := fun _ _ ↦ rfl }
      change lhs.1.2 = c2Snd (∑ᶠ O : Orb, c2OrbTerm x y O)
      rw [map_finsum c2Snd (Set.toFinite _), finsum_eq_sum_of_fintype]
      let OT : Orb := Quotient.mk _ (fun _ ↦ true)
      let OF : Orb := Quotient.mk _ (fun _ ↦ false)
      have hOT_OF : OT ≠ OF := fun h ↦ by
        rcases Quotient.exact h with ⟨_, hh⟩
        exact Bool.noConfusion (congrFun hh (QuotientGroup.mk 1))
      have hother : ∀ O : Orb, O ≠ OT → O ≠ OF → c2Snd (c2OrbTerm x y O) = 0 := fun O h1 h2 ↦ by
        let φ : Q → Bool := Quotient.out O
        let L := (MulAction.stabilizer ↥H φ).map H.subtype
        have hne : Nat.card L ≠ Nat.card H := fun heq ↦ by
          have hLH : L = H := (burnsideC2_card_eq_iff L H).mp heq
          have hconst : ∀ q₁ q₂ : Q, φ q₁ = φ q₂ := fun q₁ q₂ ↦ by
            induction q₁ using QuotientGroup.induction_on with | H g₁ =>
            induction q₂ using QuotientGroup.induction_on with | H g₂ =>
            have hmem : ((g₂ * g₁⁻¹ : ↥H) : Multiplicative (ZMod 2)) ∈ L := by
              rw [hLH]; exact (g₂ * g₁⁻¹).2
            rcases hmem with ⟨k, hk, hkg⟩; obtain rfl : k = g₂ * g₁⁻¹ := Subtype.ext hkg
            have hact := congrFun hk (QuotientGroup.mk g₂)
            rw [PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction_smul_apply] at hact
            have hq : (g₂ * g₁⁻¹)⁻¹ • (QuotientGroup.mk g₂ : Q) = QuotientGroup.mk g₁ := by
              change QuotientGroup.mk ((g₂ * g₁⁻¹)⁻¹ * g₂) = QuotientGroup.mk g₁
              rw [mul_inv_rev, inv_inv, mul_assoc]; simp
            rw [hq] at hact; exact hact
          have hOut : Quotient.mk (MulAction.orbitRel ↥H (Q → Bool)) φ = O := Quotient.out_eq O
          cases hb : φ (QuotientGroup.mk 1)
          · exact h2 (hOut.symm.trans (Quotient.sound ⟨1, funext fun q ↦ by
              change false = φ q; rw [← hb, hconst q]⟩))
          · exact h1 (hOut.symm.trans (Quotient.sound ⟨1, funext fun q ↦ by
              change true = φ q; rw [← hb, hconst q]⟩))
        let pO : burnsideC2Submodule L := @finprod (burnsideCommGreenC2.obj L)
          (DoubleCoset.Quotient (L.subgroupOf H : Set H) (K.subgroupOf H))
          (burnsideCommGreenC2.commRingOfIntObj L).toCommMonoid fun D ↦
            let s : Multiplicative (ZMod 2) := (Quotient.out D : H)
            burnsideC2Norm inf_le_left (burnsideCommGreenC2.conj s
              (map_conj_inf_map_conj_inv_eq K L s)
              (burnsideCommGreenC2.res inf_le_left
                (if φ (QuotientGroup.mk (Quotient.out D : H)) then x else y)))
        have hdef : c2OrbTerm x y O =
            burnsideC2Tr L H (Subgroup.map_subtype_le (MulAction.stabilizer ↥H φ)) pO := rfl
        change (c2OrbTerm x y O : burnsideC2Submodule H).1.2 = 0
        rw [hdef, burnsideC2Tr_coe, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
      have hsplit : (∑ O : Orb, c2Snd (c2OrbTerm x y O)) =
          c2Snd (c2OrbTerm x y OT) + c2Snd (c2OrbTerm x y OF) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ OT),
          ← Finset.add_sum_erase (Finset.univ.erase OT) _
            (Finset.mem_erase.mpr ⟨hOT_OF.symm, Finset.mem_univ OF⟩),
          Finset.sum_eq_zero fun O hO ↦ hother O
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hO)) (Finset.ne_of_mem_erase hO),
          add_zero]
      rw [hsplit, burnsideC2_tr_const_orbit hHK x y true, burnsideC2_tr_const_orbit hHK x y false]
      change (burnsideC2Norm hHK (xS + yS) : ℤ × ℤ).2 =
        (burnsideC2Norm hHK xS : ℤ × ℤ).2 + (burnsideC2Norm hHK yS : ℤ × ℤ).2
      rw [c2Snd_norm hHK hH, c2Snd_norm hHK hH, c2Snd_norm hHK hH]; split_ifs <;> rfl
  exact burnsideGreen_ext (Prod.ext hfst hsnd)

/-- **Burnside Tambara Functor $\underline{A}(C_2)$** on $C_2 = \mathbb{Z}/2\mathbb{Z}$ in
table-of-marks coordinates: $\underline{A}(C_2/e) \cong \mathbb{Z}$ and
$\underline{A}(C_2/C_2) \cong \mathbb{Z}[1, [C_2]] / ([C_2]^2 - 2[C_2])$, with multiplicative norm
$N_e^{C_2}(n) = (n^2, n) = n \cdot 1 + \frac{n(n-1)}{2}[C_2]$. -/
def burnsideTambaraC2 :
    PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.{0, 0}
      (Multiplicative (ZMod 2)) where
  toCommGreenFunctor := burnsideCommGreenC2
  norm {K H} h x := burnsideC2Norm h x
  norm_zero {K H} _ := by
    apply burnsideGreen_ext
    change (burnsideC2Norm _ (0 : burnsideC2Submodule K) : ℤ × ℤ) = (0 : ℤ × ℤ)
    rw [burnsideC2Norm_coe]; split_ifs <;> simp
  norm_one {K H} h := by
    apply burnsideGreen_ext
    change (burnsideC2Norm h (burnsideC2One K) : ℤ × ℤ) = (burnsideC2One H : ℤ × ℤ)
    rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl <;>
      first | exact absurd h burnsideC2_bot_lt_top.not_ge | simp
  norm_mul {K H} h x y := by
    let x' : burnsideC2Submodule K := x; let y' : burnsideC2Submodule K := y
    apply burnsideGreen_ext
    change (burnsideC2Norm h (burnsideC2Mul K x' y') : ℤ × ℤ) =
      (burnsideC2Mul H (burnsideC2Norm h x') (burnsideC2Norm h y') : ℤ × ℤ)
    by_cases hEq : Nat.card K = Nat.card H <;> [simp [hEq]; (simp [hEq, Prod.ext_iff]; ring)]
  norm_add {K H} hHK x y := by
    dsimp only; let _ := burnsideCommGreenC2.toMackeyFunctor.addCommMonoid K
    let _ := burnsideCommGreenC2.toMackeyFunctor.addCommMonoid H
    let _ := PaperLib.AlgebraicTopology.EquivariantMackey.tambaraColorAction K H
    exact burnsideC2_norm_add_proof hHK x y rfl rfl rfl
  norm_refl H x := by
    let x' : burnsideC2Submodule H := x; apply burnsideGreen_ext
    change (burnsideC2Norm (le_refl H) x' : ℤ × ℤ) = x'.1; simp
  norm_trans {J K H} h₁ h₂ x := by
    let x' : burnsideC2Submodule J := x; apply burnsideGreen_ext
    change (burnsideC2Norm h₂ (burnsideC2Norm h₁ x') : ℤ × ℤ) =
      (burnsideC2Norm (h₁.trans h₂) x' : ℤ × ℤ)
    rcases burnsideC2_subgroup_eq_bot_or_top J with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top K with rfl | rfl <;>
      rcases burnsideC2_subgroup_eq_bot_or_top H with rfl | rfl <;>
      first | exact absurd ‹_› burnsideC2_bot_lt_top.not_ge | simp
  conj_norm {K H K' H'} g _ _ hK hH _ := by
    obtain rfl : K' = K := ((burnsideC2_conj_eq_self K g).symm.trans hK).symm
    obtain rfl : H' = H := ((burnsideC2_conj_eq_self H g).symm.trans hH).symm; rfl
  res_norm_mackey {A B C} hAC hBC x := by
    let Q := DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C)
    let _ := Fintype.ofFinite Q
    let _ : CommRing (burnsideCommGreenC2.obj B) := burnsideCommGreenC2.commRingOfIntObj B
    let x' : burnsideC2Submodule A := x
    let f : Q → burnsideCommGreenC2.obj B := fun D ↦
      let s : Multiplicative (ZMod 2) := (Quotient.out D : C)
      burnsideC2Norm inf_le_left (burnsideCommGreenC2.conj s
        (map_conj_inf_map_conj_inv_eq A B s)
        (burnsideCommGreenC2.res inf_le_left x))
    let Rloc : CommMonoid (burnsideCommGreenC2.obj B) :=
      (burnsideCommGreenC2.commRingOfIntObj B).toCommMonoid
    change burnsideCommGreenC2.res hBC (burnsideC2Norm hAC x) = @finprod _ Q Rloc f
    by_cases hSpecial : A = ⊥ ∧ B = ⊥ ∧ C = ⊤
    · rcases hSpecial with ⟨rfl, rfl, rfl⟩
      have hsumIdx :=
        PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.relIndex_doubleCoset_sum
          (H := (⊥ : Subgroup (Multiplicative (ZMod 2)))) (le_top : (⊥ : Subgroup _) ≤ ⊤)
      rw [finsum_eq_sum_of_fintype] at hsumIdx
      simp only [bot_inf_eq, Subgroup.relIndex_self, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one, burnsideC2_relIndex_bot_top] at hsumIdx
      let lhsSub : burnsideC2Submodule ⊥ := burnsideC2Res ⊥ ⊤ hBC (burnsideC2Norm hAC x')
      let rhsSub : burnsideC2Submodule ⊥ := @finprod (burnsideCommGreenC2.obj ⊥) Q Rloc f
      have hfst : rhsSub.1.1 = ∏ q : Q, (f q : burnsideC2Submodule ⊥).1.1 := c2Fst_finprod ⊥ f
      have hterm : ∀ q : Q, (f q : burnsideC2Submodule ⊥).1.1 = x'.1.1 := fun q ↦ by
        let sq : Multiplicative (ZMod 2) := (Quotient.out q : (⊤ : Subgroup _))
        change (burnsideC2Norm inf_le_left (burnsideC2Conj _ _ sq
          (map_conj_inf_map_conj_inv_eq ⊥ ⊥ sq)
          (burnsideC2Res _ ⊥ inf_le_left x')) : ℤ × ℤ).1 = x'.1.1
        rw [burnsideC2Norm_coe]; simp only [bot_inf_eq, ↓reduceIte]
        rw [burnsideC2Conj_coe, burnsideC2Res_coe]; simp
      simp only [hterm, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hfst
      rw [← hsumIdx] at hfst; apply burnsideGreen_ext
      have hfstL : lhsSub.1.1 = x'.1.1 ^ 2 := by
        change (burnsideC2Res ⊥ ⊤ hBC (burnsideC2Norm hAC x') : ℤ × ℤ).1 = x'.1.1 ^ 2; simp
      exact Prod.ext (hfstL.trans hfst.symm) ((mem_burnsideC2Submodule_bot.mp lhsSub.2).trans
        (mem_burnsideC2Submodule_bot.mp rhsSub.2).symm)
    · refine (finprod_const_of_card_one
        (burnsideC2_doubleCoset_natCard_eq_one_of_ne_bot hAC hBC hSpecial) f _ fun q ↦ ?_).symm
      apply burnsideGreen_ext; let sq : Multiplicative (ZMod 2) := (Quotient.out q : C)
      change (burnsideC2Norm inf_le_left (burnsideC2Conj _ _ sq
          (map_conj_inf_map_conj_inv_eq A B sq)
          (burnsideC2Res _ A inf_le_left x')) : ℤ × ℤ) =
        (burnsideC2Res B C hBC (burnsideC2Norm hAC x') : ℤ × ℤ)
      rw [burnsideC2Res_coe, burnsideC2Norm_coe, burnsideC2Norm_coe, burnsideC2Conj_coe,
        burnsideC2Res_coe]
      rcases burnsideC2_subgroup_eq_bot_or_top C with rfl | rfl
      · obtain rfl : A = ⊥ := le_bot_iff.mp hAC; obtain rfl : B = ⊥ := le_bot_iff.mp hBC; simp
      · rcases burnsideC2_subgroup_eq_bot_or_top A with rfl | rfl <;>
          rcases burnsideC2_subgroup_eq_bot_or_top B with rfl | rfl <;>
          first | exact False.elim (hSpecial ⟨rfl, rfl, rfl⟩) | simp

private lemma burnsideTambara_ext {H : Subgroup (Multiplicative (ZMod 2))}
    {x y : burnsideTambaraC2.obj H}
    (h : (x : burnsideC2Submodule H).1 = (y : burnsideC2Submodule H).1) : x = y := Subtype.ext h

/-- Multiplicative unit $1 \in \underline{A}(C_2)(C_2)$ corresponding to the trivial one-point
$C_2$-set (marks $(1, 1)$). -/
def burnsideC2TopOne : burnsideTambaraC2.obj ⊤ := burnsideTambaraC2.one ⊤

/-- Free-orbit generator $[C_2] \in \underline{A}(C_2)(C_2)$ corresponding to $C_2 / e$ (marks
$(2, 0)$). -/
def burnsideC2TopFree : burnsideTambaraC2.obj ⊤ :=
  (⟨(2, 0), mem_burnsideC2Submodule_top.mpr ⟨1, by ring⟩⟩ : burnsideC2Submodule ⊤)

/-- Multiplicative unit $1 \in \underline{A}(C_2)(e)$ at the trivial subgroup $\perp \le C_2$. -/
def burnsideC2BotOne : burnsideTambaraC2.obj ⊥ := burnsideTambaraC2.one ⊥

/-- In $\underline{A}(C_2)(C_2)$, the free-orbit class satisfies $[C_2]^2 = 2[C_2]$. -/
theorem burnsideTambaraC2_mul_topFree :
    burnsideTambaraC2.mul ⊤ burnsideC2TopFree burnsideC2TopFree = (2 : ℤ) • burnsideC2TopFree := by
  let fSub : burnsideC2Submodule ⊤ := burnsideC2TopFree; apply burnsideTambara_ext
  change (burnsideC2Mul ⊤ fSub fSub : ℤ × ℤ) = (2 : ℤ) • (fSub : ℤ × ℤ)
  simp [fSub, burnsideC2TopFree]

/-- The free-orbit class $[C_2] \in \underline{A}(C_2)(C_2)$ is nonzero. -/
theorem burnsideTambaraC2_topFree_ne_zero : burnsideC2TopFree ≠ 0 := fun h0 ↦ by
  have hval : (2 : ℤ) = 0 :=
    congrArg (fun z : burnsideTambaraC2.obj ⊤ ↦ (z : burnsideC2Submodule ⊤).1.1) h0
  omega

/-- Restriction along $e \le C_2$ sends $[C_2]$ to $2 \cdot 1_e$. -/
theorem burnsideTambaraC2_res_topFree :
    burnsideTambaraC2.res (bot_le : (⊥ : Subgroup _) ≤ ⊤) burnsideC2TopFree =
      (2 : ℤ) • burnsideC2BotOne := by
  let fSub : burnsideC2Submodule ⊤ := burnsideC2TopFree
  let bSub : burnsideC2Submodule ⊥ := burnsideC2BotOne; apply burnsideTambara_ext
  change (burnsideC2Res ⊥ ⊤ bot_le fSub : ℤ × ℤ) = (2 : ℤ) • (bSub : ℤ × ℤ)
  rw [burnsideC2Res_coe]
  simp [fSub, bSub, burnsideC2TopFree, burnsideC2BotOne, burnsideTambaraC2, burnsideCommGreenC2]

/-- Additive transfer along $e \le C_2$ sends $1_e$ to $[C_2]$. -/
theorem burnsideTambaraC2_tr_botOne :
    burnsideTambaraC2.tr (bot_le : (⊥ : Subgroup _) ≤ ⊤) burnsideC2BotOne = burnsideC2TopFree := by
  let fSub : burnsideC2Submodule ⊤ := burnsideC2TopFree
  let bSub : burnsideC2Submodule ⊥ := burnsideC2BotOne; apply burnsideTambara_ext
  change (burnsideC2Tr ⊥ ⊤ bot_le bSub : ℤ × ℤ) = (fSub : ℤ × ℤ)
  rw [burnsideC2Tr_coe]
  simp [fSub, bSub, burnsideC2TopFree, burnsideC2BotOne, burnsideTambaraC2, burnsideCommGreenC2]

/-- Restriction composed with transfer on $\underline{A}(C_2)(e)$ equals multiplication by $2$. -/
theorem burnsideTambaraC2_res_tr (x : burnsideTambaraC2.obj ⊥) :
    burnsideTambaraC2.res (bot_le : (⊥ : Subgroup _) ≤ ⊤)
      (burnsideTambaraC2.tr (bot_le : (⊥ : Subgroup _) ≤ ⊤) x) = (2 : ℤ) • x := by
  let xSub : burnsideC2Submodule ⊥ := x; apply burnsideTambara_ext
  change (burnsideC2Res ⊥ ⊤ bot_le (burnsideC2Tr ⊥ ⊤ bot_le xSub) : ℤ × ℤ) =
    (2 : ℤ) • (xSub : ℤ × ℤ)
  exact Prod.ext (by simp) (by simp [mem_burnsideC2Submodule_bot.mp xSub.2])

/-- The multiplicative Tambara norm satisfies
$N_e^{C_2}(n \cdot 1_e) = n \cdot 1_{C_2} + \frac{n(n-1)}{2}[C_2]$. -/
theorem burnsideTambaraC2_norm_botOne (n : ℤ) :
    burnsideTambaraC2.norm (bot_le : (⊥ : Subgroup _) ≤ ⊤) (n • burnsideC2BotOne) =
      n • burnsideC2TopOne + ((n * (n - 1)) / 2) • burnsideC2TopFree := by
  have heven : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      [exact ⟨k * (2 * k - 1), by ring⟩; exact ⟨(2 * k + 1) * k, by ring⟩]
  have hdiv : 2 * ((n * (n - 1)) / 2) = n * (n - 1) := Int.mul_ediv_cancel' heven
  let nbSub : burnsideC2Submodule ⊥ := (n • burnsideC2BotOne : burnsideTambaraC2.obj ⊥)
  let fSub : burnsideC2Submodule ⊤ := burnsideC2TopFree
  let oSub : burnsideC2Submodule ⊤ := burnsideC2TopOne
  apply burnsideTambara_ext
  change (burnsideC2Norm (K := ⊥) (H := ⊤) bot_le nbSub : ℤ × ℤ) =
    n • (oSub : ℤ × ℤ) + ((n * (n - 1)) / 2) • (fSub : ℤ × ℤ)
  have hnb1 : nbSub.1.1 = n := by
    change (n • (burnsideC2One ⊥ : ℤ × ℤ)).1 = n; rw [burnsideC2One_coe]; simp
  have hL : (burnsideC2Norm (K := ⊥) (H := ⊤) bot_le nbSub : ℤ × ℤ) = ((n : ℤ) ^ 2, n) := by
    rw [burnsideC2Norm_coe, hnb1]; simp
  have ho : (oSub : ℤ × ℤ) = (1, 1) := by
    change (burnsideC2One ⊤ : ℤ × ℤ) = (1, 1); rw [burnsideC2One_coe]; simp
  have hR : n • (oSub : ℤ × ℤ) + ((n * (n - 1)) / 2) • (fSub : ℤ × ℤ) =
      (n + 2 * ((n * (n - 1)) / 2), n) := by
    rw [ho, show (fSub : ℤ × ℤ) = (2, 0) from rfl]; ext <;> simp; ring
  rw [hL, hR, Prod.ext_iff]; exact ⟨by linear_combination -hdiv, rfl⟩

example : burnsideTambaraC2.mul ⊤ burnsideC2TopFree burnsideC2TopFree =
    (2 : ℤ) • burnsideC2TopFree ∧ burnsideC2TopFree ≠ 0 :=
  ⟨burnsideTambaraC2_mul_topFree, burnsideTambaraC2_topFree_ne_zero⟩

end PaperLib.AlgebraicTopology.Equivariant
