module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Primitivity
public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.RootSystem.FiniteType.TypeA
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.LinearAlgebra.RootSystem.RootLength

/-!
# Boundary Simple-Root Sums and Parabolic Weyl Shifts
(`thm:restricted-root-primitivity-minimality` (3))

This module formalizes parts `(3a)` and `(3b)`:

* **Boundary simple-root sum `(3a)`**:
  `RootPairing.Base.sum_pairingIn_highestRoot_eq_two_of_hasCartanType_A`,
  `RootPairing.Base.sum_pairingIn_highestRoot_eq_two_iff_hasCartanType_A`,
  `RootPairing.Base.sum_pairingIn_highestRoot_eq_ite`, and
  `RootPairing.Base.sum_pairingIn_restrictedSimpleBase_highestRestrictedRoot`.
* **Parabolic Weyl shift `(3b)`**:
  `RootPairing.Base.toLinearMap_twoLeviWeylVector_restrictedCoroot_eq_zero`,
  `RootPairing.Base.toLinearMap_twoParabolicWeylVector_restrictedCoroot`,
  `RootPairing.Base.toLinearMap_leviWeylVector_restrictedCoroot_eq_zero`, and
  `RootPairing.Base.toLinearMap_parabolicWeylVector_restrictedCoroot`.
-/

public section

open Function Set Submodule

noncomputable section

namespace RootPairing

namespace Base

section BoundaryPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] (b : P.Base)

private lemma cartanMatrix_A_row_sum (r : ℕ) (a : Fin r) :
    ∑ j : Fin r, CartanMatrix.A r a j =
      (if a.1 = 0 then 1 else 0) + (if a.1 + 1 = r then 1 else 0) := by
  have hentry : ∀ j : Fin r, CartanMatrix.A r a j =
      (if j = a then 2 else 0) + (if a.1 + 1 = j.1 then -1 else 0) +
        (if j.1 + 1 = a.1 then -1 else 0) := fun j ↦ by
    by_cases hja : j = a
    · subst hja
      simp [CartanMatrix.A]
    · have haj : a ≠ j := Ne.symm hja
      simp only [CartanMatrix.A, Matrix.of_apply, haj, ↓reduceIte, hja, zero_add]
      by_cases h1 : a.1 + 1 = j.1
      · have h2 : ¬ j.1 + 1 = a.1 := by omega
        simp [h1, h2]
      · by_cases h2 : j.1 + 1 = a.1 <;> simp [h1, h2]
  simp_rw [hentry, Finset.sum_add_distrib]
  have h0 : ∑ j : Fin r, (if j = a then (2 : ℤ) else 0) = 2 := by simp
  have h1 : ∑ j : Fin r, (if a.1 + 1 = j.1 then (-1 : ℤ) else 0) =
      if a.1 + 1 = r then 0 else -1 := by
    by_cases hr : a.1 + 1 = r
    · simp only [hr, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with h <;> omega
    · have hlt : a.1 + 1 < r := by omega
      simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨a.1 + 1, hlt⟩ : Fin r)]
      · simp
      · intro j _ hj
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hj
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h2 : ∑ j : Fin r, (if j.1 + 1 = a.1 then (-1 : ℤ) else 0) =
      if a.1 = 0 then 0 else -1 := by
    by_cases ha0 : a.1 = 0
    · simp only [ha0, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · have hlt : a.1 - 1 < r := by omega
      simp only [ha0, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨a.1 - 1, hlt⟩ : Fin r)]
      · simp [show a.1 - 1 + 1 = a.1 by omega]
      · intro j _ hj
        split_ifs with h
        · exact absurd (Fin.ext (by omega : j.1 = a.1 - 1)) hj
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [h0, h1, h2]
  split_ifs <;> omega

omit [P.IsRootSystem] in
/-- If `(P, b)` has Cartan type `A_r`, then the sum of pairings of all simple roots with the
highest coroot equals `2`. -/
theorem sum_pairingIn_highestRoot_eq_two_of_hasCartanType_A {r : ℕ}
    (hA : TauCeti.HasCartanType P b (.A r)) :
    ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot = 2 := by
  classical
  obtain ⟨e₀, he₀⟩ := (TauCeti.hasCartanType_iff b (.A r)).mp hA
  have hrank : (TauCeti.DynkinType.A r).rank = r := rfl
  let e : b.support ≃ Fin r := e₀.trans (finCongr hrank)
  have he : ∀ i j : b.support, b.cartanMatrix i j = CartanMatrix.A r (e i) (e j) := fun i j ↦ by
    rw [he₀ i j, TauCeti.DynkinType.cartanMatrix_A]
    rfl
  have hr : 0 < r := by
    obtain ⟨k, hk⟩ := b.support_nonempty
    exact Nat.zero_lt_of_lt (e ⟨k, hk⟩).isLt
  have hprefix : ∀ k : ℕ, k < r →
      ∃ i : ι, P.root i = ∑ j : Fin r, if j.1 ≤ k then P.root (e.symm j).1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨(e.symm ⟨0, hk⟩).1, ?_⟩
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin r)]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Nat.le_zero.mp h)) hj
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk1
      obtain ⟨i, hi⟩ := ih (by omega)
      let s := e.symm ⟨k + 1, hk1⟩
      have hpair : P.pairingIn ℤ i s.1 = -1 := by
        rw [P.pairingIn_eq_sum_of_root_eq_sum (s := b.support) (f := fun u ↦
          if hu : u ∈ b.support then
            (if (e ⟨u, hu⟩).1 ≤ k then (1 : ℤ) else 0) else 0) (by
              rw [hi, ← Finset.sum_coe_sort b.support, ← Equiv.sum_comp e.symm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [(e.symm j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
              split_ifs <;> simp)]
        rw [← Finset.sum_coe_sort b.support, ← Equiv.sum_comp e.symm]
        simp only [(e.symm _).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        have hstep : ∀ j : Fin r, (if j.1 ≤ k then (1 : ℤ) else 0) *
            P.pairingIn ℤ (e.symm j).1 s.1 =
            if j = ⟨k, by omega⟩ then -1 else 0 := fun j ↦ by
          by_cases hjk : j.1 ≤ k
          · have hcm : P.pairingIn ℤ (e.symm j).1 s.1 = CartanMatrix.A r j ⟨k + 1, hk1⟩ := by
              change b.cartanMatrix (e.symm j) (e.symm ⟨k + 1, hk1⟩) = _
              rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h), one_mul, hcm]
            by_cases hjeq : j = ⟨k, by omega⟩
            · simp [CartanMatrix.A, hjeq]
            · have hne : j ≠ ⟨k + 1, hk1⟩ := by simp [Fin.ext_iff]; omega
              have hval : j.1 ≠ k := fun h ↦ hjeq (Fin.ext h)
              simp only [CartanMatrix.A, Matrix.of_apply, hne, ↓reduceIte, hjeq]
              split_ifs <;> omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), zero_mul]
            have hne : j ≠ ⟨k, by omega⟩ := fun h ↦ hjk (by rw [h])
            simp [hne]
        simp_rw [hstep]
        simp
      have hne_neg : P.root i ≠ -P.root s.1 := fun hneg ↦ by
        have hsum0 : P.root i + P.root s.1 = 0 := by rw [hneg, neg_add_cancel]
        have hlin : ∑ u : b.support,
            (((if (e u).1 ≤ k then (1 : ℤ) else 0) +
              (if u = s then (1 : ℤ) else 0) : ℤ) : K) • P.root u.1 = 0 := by
          simp_rw [Int.cast_add, add_smul, Finset.sum_add_distrib]
          have hs1 : ∑ u : b.support,
              ((if (e u).1 ≤ k then (1 : ℤ) else 0 : ℤ) : K) • P.root u.1 = P.root i := by
            rw [← Equiv.sum_comp e.symm, hi]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Equiv.apply_symm_apply]; split_ifs <;> simp
          have hs2 : ∑ u : b.support,
              ((if u = s then (1 : ℤ) else 0 : ℤ) : K) • P.root u.1 = P.root s.1 := by simp
          rw [hs1, hs2, hsum0]
        have hs0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hlin s
        dsimp only [s] at hs0
        rw [Equiv.apply_symm_apply] at hs0
        simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte, zero_add] at hs0
        simp at hs0
      obtain ⟨i', hi'⟩ :=
        P.root_add_root_mem_of_pairingIn_neg (by omega : P.pairingIn ℤ i s.1 < 0) hne_neg
      refine ⟨i', hi'.trans ?_⟩
      rw [hi]
      have hs_sum :
          P.root s.1 = ∑ j : Fin r, if j.1 = k + 1 then P.root (e.symm j).1 else 0 := by
        rw [Finset.sum_eq_single (⟨k + 1, hk1⟩ : Fin r)]
        · simp [s]
        · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hs_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.1 ≤ k
      · have hne : j.1 ≠ k + 1 := by omega
        have hle : j.1 ≤ k + 1 := by omega
        simp [hjk, hne, hle]
      · by_cases hj1 : j.1 = k + 1
        · simp [hj1]
        · have hle : ¬ j.1 ≤ k + 1 := by omega
          simp [hjk, hj1, hle]
  obtain ⟨i_all, hi_all⟩ := hprefix (r - 1) (Nat.sub_lt hr Nat.one_pos)
  have hi_sum : P.root i_all = ∑ u ∈ b.support, P.root u := by
    rw [hi_all, ← Finset.sum_coe_sort b.support, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by have := j.isLt; omega) h]
  have hi_pos : b.IsPos i_all := by
    rw [b.isPos_iff, b.height_eq_sum (f := fun _ ↦ (1 : ℤ)) (by rw [hi_sum]; simp)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_pos.mpr b.support_nonempty
  have hi_dom_left : ∀ u ∈ b.support, 0 ≤ P.pairingIn ℤ i_all u := fun u hu ↦ by
    rw [P.pairingIn_eq_sum_of_root_eq_sum (s := b.support) (f := fun _ ↦ (1 : ℤ))
      (by rw [hi_sum]; simp)]
    simp_rw [one_mul]
    rw [← Finset.sum_coe_sort b.support, ← Equiv.sum_comp e.symm]
    have hrow : ∑ x : Fin r, P.pairingIn ℤ (e.symm x).1 u =
        ∑ x : Fin r, CartanMatrix.A r (e ⟨u, hu⟩) x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change b.cartanMatrix (e.symm x) ⟨u, hu⟩ = _
      rw [he, Equiv.apply_symm_apply, (CartanMatrix.A_isSymm r).apply]
    rw [hrow, cartanMatrix_A_row_sum]
    split_ifs <;> omega
  let : Fintype ι := Fintype.ofFinite ι
  let B₀ := P.posRootForm ℤ
  have hsl : (TauCeti.DynkinType.A r).IsSimplyLaced := by
    simp [TauCeti.DynkinType.isSimplyLaced_A]
  have hlen : B₀.rootLength i_all = B₀.rootLength b.highestRoot :=
    b.rootLength_const_of_isSimplyLaced hA (TauCeti.DynkinType.valid_A.mpr hr) hsl
      i_all b.highestRoot
  have hΘ_dom_left : ∀ u ∈ b.support, 0 ≤ P.pairingIn ℤ b.highestRoot u := fun u hu ↦ by
    have hswap := B₀.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) b.highestRoot u
    have hpos1 := B₀.rootLength_pos b.highestRoot
    have hpos2 := B₀.rootLength_pos u
    have hle := b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support hu)
    nlinarith
  have heq_Θ : i_all = b.highestRoot :=
    b.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B₀ hi_dom_left hΘ_dom_left hlen
  have hΘ_sum : P.root b.highestRoot = ∑ u ∈ b.support, P.root u := heq_Θ ▸ hi_sum
  have h2 : P.pairingIn ℤ b.highestRoot b.highestRoot = 2 := P.pairingIn_same ℤ b.highestRoot
  rw [P.pairingIn_eq_sum_of_root_eq_sum (s := b.support) (f := fun _ ↦ (1 : ℤ))
    (by rw [hΘ_sum]; simp)] at h2
  simpa using h2

/-- Characterization of Cartan type `A_r` by the boundary simple-root sum `∑ α = 2` against
`Θ^∨` (`thm:restricted-root-primitivity-minimality` (3a)). -/
theorem sum_pairingIn_highestRoot_eq_two_iff_hasCartanType_A :
    ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot = 2 ↔
      ∃ r : ℕ, TauCeti.HasCartanType P b (.A r) := by
  refine ⟨fun hsum ↦ ?_,
    fun ⟨r, hA⟩ ↦ b.sum_pairingIn_highestRoot_eq_two_of_hasCartanType_A hA⟩
  classical
  by_cases hcard1 : b.support.card = 1
  · refine ⟨1, ?_⟩
    rw [← hcard1]
    refine TauCeti.hasCartanType_A_of_isSimplyLaced_of_degree_le_two b ?_ ?_
    · rw [(TauCeti.isFiniteType_cartanMatrix b).isSimplyLaced_iff]
      intro i j hij
      exfalso
      have huniq : ∀ x y : b.support, x = y :=
        Fintype.card_le_one_iff.mp (by rw [Fintype.card_coe]; omega)
      exact hij (huniq i j)
    · intro i
      have hle : (TauCeti.diagramGraph b.cartanMatrix).degree i ≤ Fintype.card b.support - 1 :=
        Nat.le_pred_of_lt ((TauCeti.diagramGraph b.cartanMatrix).degree_lt_card_verts i)
      rw [Fintype.card_coe, hcard1] at hle
      omega
  · have hcard2 : 2 ≤ b.support.card := by
      have hpos := Finset.card_pos.mpr b.support_nonempty
      omega
    have hΘ_not : b.highestRoot ∉ b.support := fun h ↦ by
      have h1 := b.height_one_of_mem_support h
      obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
      have h2 : 2 ≤ b.height b.highestRoot := by
        rw [b.height_eq_sum (f := fun k ↦ (f k : ℤ)) (by simp [hf_eq, natCast_zsmul])]
        calc (2 : ℤ) ≤ b.support.card := by exact_mod_cast hcard2
          _ = ∑ _ ∈ b.support, (1 : ℤ) := by simp
          _ ≤ ∑ k ∈ b.support, (f k : ℤ) :=
              Finset.sum_le_sum fun k hk ↦ by exact_mod_cast hf_pos k hk
      omega
    have h01 : ∀ k ∈ b.support, P.pairingIn ℤ k b.highestRoot = 0 ∨
        P.pairingIn ℤ k b.highestRoot = 1 := fun k hk ↦
      b.pairingIn_highestRoot_right_eq_zero_or_eq_one (b.isPos_of_mem_support hk)
        (fun h ↦ hΘ_not (h ▸ hk))
    have hpos_card :
        2 ≤ (b.support.filter (fun k ↦ P.pairingIn ℤ k b.highestRoot = 1)).card := by
      have hsplit_sum : ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot =
          ((b.support.filter (fun k ↦ P.pairingIn ℤ k b.highestRoot = 1)).card : ℤ) := by
        have hterm : ∀ k ∈ b.support, P.pairingIn ℤ k b.highestRoot =
            if P.pairingIn ℤ k b.highestRoot = 1 then 1 else 0 := fun k hk ↦ by
          rcases h01 k hk with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      omega
    obtain ⟨u, hu_f, v, hv_f, huv⟩ := Finset.one_lt_card.mp hpos_card
    have hu_supp : u ∈ b.support := (Finset.mem_filter.mp hu_f).1
    have hv_supp : v ∈ b.support := (Finset.mem_filter.mp hv_f).1
    have hu_pair : P.pairingIn ℤ u b.highestRoot = 1 := (Finset.mem_filter.mp hu_f).2
    have hv_pair : P.pairingIn ℤ v b.highestRoot = 1 := (Finset.mem_filter.mp hv_f).2
    have hrest :
        ∀ k ∈ b.support, k ≠ u → k ≠ v → P.pairingIn ℤ k b.highestRoot = 0 := by
      intro k hk hku hkv
      have hsub : ∀ x ∈ b.support, x ≠ u → x ≠ v →
          0 ≤ P.pairingIn ℤ x b.highestRoot := fun x hx _ _ ↦
        b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support hx)
      have hrem : ∑ x ∈ (b.support.erase u).erase v, P.pairingIn ℤ x b.highestRoot = 0 := by
        have h1 := Finset.add_sum_erase b.support
          (fun x ↦ P.pairingIn ℤ x b.highestRoot) hu_supp
        have hv_er : v ∈ b.support.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_supp⟩
        have h2 := Finset.add_sum_erase (b.support.erase u)
          (fun x ↦ P.pairingIn ℤ x b.highestRoot) hv_er
        omega
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x hx ↦ hsub x (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx))] at hrem
      exact hrem k (Finset.mem_erase.mpr ⟨hkv, Finset.mem_erase.mpr ⟨hku, hk⟩⟩)
    have hreach := (TauCeti.connected_diagramGraph_cartanMatrix b) ⟨u, hu_supp⟩ ⟨v, hv_supp⟩
    obtain ⟨m, w, hw0, hwm, hw_inj, hw_adj, hw_no_chord⟩ :=
      (TauCeti.isFiniteType_cartanMatrix b).exists_chain_of_reachable hreach
    have hm_pos : 0 < m := by
      by_contra! hm0
      have hm0' : m = 0 := by omega
      subst hm0'
      exact huv (congrArg Subtype.val (hw0.symm.trans hwm))
    let : Fintype ι := Fintype.ofFinite ι
    let B₁ := P.flip.posRootForm ℤ
    let ℓ : ℕ → ℤ := fun r ↦ B₁.rootLength (w r).1
    have hℓ_pos : ∀ r, 0 < ℓ r := fun r ↦ B₁.rootLength_pos (w r).1
    have htwo_form : ∀ i j : ι,
        2 * B₁.posForm (P.flip.rootSpanMem ℤ i) (P.flip.rootSpanMem ℤ j) =
          P.pairingIn ℤ i j * B₁.rootLength i := fun i j ↦ by
      have h1 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ i) (P.flip.rootSpanMem ℤ j) =
          P.flip.pairingIn ℤ i j * B₁.rootLength j := by
        apply FaithfulSMul.algebraMap_injective ℤ K
        rw [map_mul, map_mul, map_ofNat, B₁.algebraMap_posForm, B₁.algebraMap_rootLength,
          P.flip.algebraMap_pairingIn ℤ]
        exact B₁.toInvariantForm.two_mul_apply_root_root i j
      have hflip : P.flip.pairingIn ℤ j i = P.pairingIn ℤ i j := by
        apply FaithfulSMul.algebraMap_injective ℤ K
        rw [P.flip.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ, RootPairing.pairing_flip]
      rw [h1, B₁.pairingIn_mul_eq_pairingIn_mul_swap (S := ℤ) j i, hflip]
    have hℓ_Θ_le : ∀ r, P.pairingIn ℤ (w r).1 b.highestRoot = 1 →
        B₁.rootLength b.highestRoot ≤ ℓ r := fun r hr1 ↦ by
      have hpair_pos : 0 < P.pairingIn ℤ b.highestRoot (w r).1 :=
        (zero_lt_pairingIn_iff' P ℤ).mp (by omega)
      have h1 := htwo_form (w r).1 b.highestRoot
      have h2 := htwo_form b.highestRoot (w r).1
      have hsymm := B₁.isSymm_posForm.eq (P.flip.rootSpanMem ℤ (w r).1)
        (P.flip.rootSpanMem ℤ b.highestRoot)
      rw [RingHom.id_apply] at hsymm
      rw [hsymm, h2, hr1, one_mul] at h1
      have hpos_Θ := B₁.rootLength_pos b.highestRoot
      nlinarith
    have hℓ0 : B₁.rootLength b.highestRoot ≤ ℓ 0 :=
      hℓ_Θ_le 0 (by rw [hw0]; exact hu_pair)
    have hℓm : B₁.rootLength b.highestRoot ≤ ℓ m :=
      hℓ_Θ_le m (by rw [hwm]; exact hv_pair)
    let y : P.flip.rootSpan ℤ := ∑ r ∈ Finset.range (m + 1), P.flip.rootSpanMem ℤ (w r).1
    have hform_y_Θ :
        2 * B₁.posForm y (P.flip.rootSpanMem ℤ b.highestRoot) = ℓ 0 + ℓ m := by
      dsimp only [y]
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1) (P.flip.rootSpanMem ℤ b.highestRoot) =
            if r = 0 then ℓ 0 else if r = m then ℓ m else 0 := fun r hr ↦ by
        rw [htwo_form]
        by_cases hr0 : r = 0
        · subst hr0
          have h0 : (w 0).1 = u := congrArg Subtype.val hw0
          simp [ℓ, h0, hu_pair]
        · by_cases hrm : r = m
          · subst hrm
            have hm : (w r).1 = v := congrArg Subtype.val hwm
            simp [ℓ, hm, hv_pair, hr0]
          · have hne_u : (w r).1 ≠ u := fun h ↦ hr0 <| hw_inj (Finset.mem_range_succ_iff.mp hr)
              (Nat.zero_le m) (Subtype.ext (h.trans (congrArg Subtype.val hw0.symm)))
            have hne_v : (w r).1 ≠ v := fun h ↦ hrm <| hw_inj (Finset.mem_range_succ_iff.mp hr)
              (le_refl m) (Subtype.ext (h.trans (congrArg Subtype.val hwm.symm)))
            rw [hrest (w r).1 (w r).2 hne_u hne_v, zero_mul,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hrm)]
      rw [Finset.sum_congr rfl hterm]
      have hsplit_ite : ∀ r ∈ Finset.range (m + 1),
          (if r = 0 then ℓ 0 else if r = m then ℓ m else 0) =
            (if r = 0 then ℓ 0 else 0) + (if r = m then ℓ m else 0) := fun r _ ↦ by
        by_cases h0 : r = 0
        · subst h0; simp [hm_pos.ne'.symm]
        · by_cases hm : r = m
          · subst hm; simp [hm_pos.ne']
          · simp [h0, hm]
      rw [Finset.sum_congr rfl hsplit_ite, Finset.sum_add_distrib]
      simp
    have hedge_le : ∀ r, r < m →
        4 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1) (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤
          -(ℓ r + ℓ (r + 1)) := fun r hr ↦ by
      have h1 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
          (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤ -ℓ r := by
        rw [htwo_form]
        have hne : (w r).1 ≠ (w (r + 1)).1 := fun h ↦ by
          have := hw_inj (by omega : r ≤ m) (by omega : r + 1 ≤ m) (Subtype.ext h)
          omega
        have hle0 := b.pairingIn_le_zero_of_ne hne (w r).2 (w (r + 1)).2
        have hnz : P.pairingIn ℤ (w r).1 (w (r + 1)).1 ≠ 0 := hw_adj r hr
        have hle1 : P.pairingIn ℤ (w r).1 (w (r + 1)).1 ≤ -1 := by omega
        have hpos := hℓ_pos r
        nlinarith
      have h2 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
          (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤ -ℓ (r + 1) := by
        have hsymm := B₁.isSymm_posForm.eq (P.flip.rootSpanMem ℤ (w r).1)
          (P.flip.rootSpanMem ℤ (w (r + 1)).1)
        rw [RingHom.id_apply] at hsymm
        rw [hsymm, htwo_form]
        have hne : (w (r + 1)).1 ≠ (w r).1 := fun h ↦ by
          have := hw_inj (by omega : r + 1 ≤ m) (by omega : r ≤ m) (Subtype.ext h)
          omega
        have hle0 := b.pairingIn_le_zero_of_ne hne (w (r + 1)).2 (w r).2
        have hnz : P.pairingIn ℤ (w (r + 1)).1 (w r).1 ≠ 0 := fun h0 ↦
          hw_adj r hr (b.cartanMatrix_apply_eq_zero_iff_symm.mp h0)
        have hle1 : P.pairingIn ℤ (w (r + 1)).1 (w r).1 ≤ -1 := by omega
        have hpos := hℓ_pos (r + 1)
        nlinarith
      linarith
    have htele : (∑ r ∈ Finset.range (m + 1), 2 * ℓ r) -
        ∑ r ∈ Finset.range m, (ℓ r + ℓ (r + 1)) = ℓ 0 + ℓ m := by
      clear *-
      induction m with
      | zero => simp; ring
      | succ k ih =>
        rw [Finset.sum_range_succ (fun r ↦ 2 * ℓ r) (k + 1),
          Finset.sum_range_succ (fun r ↦ ℓ r + ℓ (r + 1)) k]
        linarith
    have hform_y_y_exact :
        2 * B₁.posForm y y =
          (∑ r ∈ Finset.range (m + 1), 2 * ℓ r) +
            ∑ r ∈ Finset.range m,
              4 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
                (P.flip.rootSpanMem ℤ (w (r + 1)).1) := by
      dsimp only [y]
      simp_rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      have hinner : ∀ r ∈ Finset.range (m + 1),
          (∑ s ∈ Finset.range (m + 1),
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1) (P.flip.rootSpanMem ℤ (w s).1)) =
            2 * ℓ r +
              (if r < m then
                2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
                  (P.flip.rootSpanMem ℤ (w (r + 1)).1) else 0) +
              (if 0 < r then
                2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r - 1)).1)
                  (P.flip.rootSpanMem ℤ (w r).1) else 0) := fun r hr ↦ by
        have hr_le : r ≤ m := Finset.mem_range_succ_iff.mp hr
        have hsplit_s : ∀ s ∈ Finset.range (m + 1),
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1) (P.flip.rootSpanMem ℤ (w s).1) =
              (if s = r then 2 * ℓ r else 0) +
              (if r < m ∧ s = r + 1 then
                2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
                  (P.flip.rootSpanMem ℤ (w (r + 1)).1) else 0) +
              (if 0 < r ∧ s = r - 1 then
                2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r - 1)).1)
                  (P.flip.rootSpanMem ℤ (w r).1) else 0) := fun s hs ↦ by
          have hs_le : s ≤ m := Finset.mem_range_succ_iff.mp hs
          by_cases hsr : s = r
          · subst hsr
            have hdiag : B₁.posForm (P.flip.rootSpanMem ℤ (w s).1)
                (P.flip.rootSpanMem ℤ (w s).1) = ℓ s := rfl
            rw [hdiag]
            simp [show ¬ (0 < s ∧ s = s - 1) by omega]
          · by_cases hsr1 : r < m ∧ s = r + 1
            · obtain ⟨hrm, rfl⟩ := hsr1
              simp [show ¬ (0 < r ∧ r + 1 = r - 1) by omega, hrm]
            · by_cases hs1r : 0 < r ∧ s = r - 1
              · obtain ⟨hr0, rfl⟩ := hs1r
                have hsymm := B₁.isSymm_posForm.eq (P.flip.rootSpanMem ℤ (w (r - 1)).1)
                  (P.flip.rootSpanMem ℤ (w r).1)
                rw [RingHom.id_apply] at hsymm
                simp [hsr, hr0, hsymm]
              · simp only [hsr, ↓reduceIte, hsr1, hs1r, add_zero]
                rw [htwo_form]
                have hzero : P.pairingIn ℤ (w r).1 (w s).1 = 0 := by
                  rcases lt_trichotomy r s with hlt | heq | hgt
                  · exact hw_no_chord r s (by omega) hs_le
                  · exact absurd heq.symm hsr
                  · exact b.cartanMatrix_apply_eq_zero_iff_symm.mp
                      (hw_no_chord s r (by omega) hr_le)
                rw [hzero, zero_mul]
        rw [Finset.sum_congr rfl hsplit_s, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have s1 : (∑ s ∈ Finset.range (m + 1), if s = r then 2 * ℓ r else 0) = 2 * ℓ r := by
          simp [hr]
        have s2 : (∑ s ∈ Finset.range (m + 1), if r < m ∧ s = r + 1 then
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1) else 0) =
            if r < m then
              2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
                (P.flip.rootSpanMem ℤ (w (r + 1)).1) else 0 := by
          by_cases hrm : r < m
          · simp [hrm, show r + 1 < m + 1 by omega]
          · simp [hrm]
        have s3 : (∑ s ∈ Finset.range (m + 1), if 0 < r ∧ s = r - 1 then
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r - 1)).1)
              (P.flip.rootSpanMem ℤ (w r).1) else 0) =
            if 0 < r then
              2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r - 1)).1)
                (P.flip.rootSpanMem ℤ (w r).1) else 0 := by
          by_cases hr0 : 0 < r
          · simp [hr0, show r - 1 < m + 1 by omega]
          · simp [hr0]
        rw [s1, s2, s3]
      rw [Finset.sum_comm, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      have ha : (∑ r ∈ Finset.range (m + 1), if r < m then
          2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
            (P.flip.rootSpanMem ℤ (w (r + 1)).1) else 0) =
          ∑ r ∈ Finset.range m,
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1) := by
        rw [Finset.sum_range_succ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), add_zero]
        exact Finset.sum_congr rfl fun r hr ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h
      have hb : (∑ r ∈ Finset.range (m + 1), if 0 < r then
          2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r - 1)).1)
            (P.flip.rootSpanMem ℤ (w r).1) else 0) =
          ∑ r ∈ Finset.range m,
            2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1) := by
        rw [Finset.sum_range_succ' _ m,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)), add_zero]
        exact Finset.sum_congr rfl fun r _ ↦ by simp
      rw [ha, hb, add_assoc, ← Finset.sum_add_distrib]
      congr 1; congr 1; ext r; ring
    have hform_y_y : 2 * B₁.posForm y y ≤ ℓ 0 + ℓ m := by
      rw [hform_y_y_exact]
      have hsum_edge : ∑ r ∈ Finset.range m,
          4 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
            (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤
          -∑ r ∈ Finset.range m, (ℓ r + ℓ (r + 1)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun r hr ↦ by
          have := hedge_le r (Finset.mem_range.mp hr); omega
      omega
    have hdiff_nonneg : 0 ≤ B₁.posForm (y - P.flip.rootSpanMem ℤ b.highestRoot)
        (y - P.flip.rootSpanMem ℤ b.highestRoot) := by
      by_cases h0 : y - P.flip.rootSpanMem ℤ b.highestRoot = 0
      · simp [h0]
      · exact (P.flip.posRootForm_posForm_pos_of_ne_zero ℤ h0).le
    have hdiff_expand : 2 * B₁.posForm (y - P.flip.rootSpanMem ℤ b.highestRoot)
        (y - P.flip.rootSpanMem ℤ b.highestRoot) =
        2 * B₁.posForm y y - 4 * B₁.posForm y (P.flip.rootSpanMem ℤ b.highestRoot) +
          2 * B₁.rootLength b.highestRoot := by
      have hsymm := B₁.isSymm_posForm.eq y (P.flip.rootSpanMem ℤ b.highestRoot)
      rw [RingHom.id_apply] at hsymm
      change _ = _ - _ + 2 * B₁.posForm (P.flip.rootSpanMem ℤ b.highestRoot)
        (P.flip.rootSpanMem ℤ b.highestRoot)
      simp only [map_sub, LinearMap.sub_apply, hsymm]
      ring
    have hdiff_zero : y - P.flip.rootSpanMem ℤ b.highestRoot = 0 := by
      by_contra hne
      have hpos : 0 < B₁.posForm (y - P.flip.rootSpanMem ℤ b.highestRoot)
          (y - P.flip.rootSpanMem ℤ b.highestRoot) :=
        P.flip.posRootForm_posForm_pos_of_ne_zero ℤ hne
      omega
    have hy_eq : y.1 = P.coroot b.highestRoot := congrArg Subtype.val (sub_eq_zero.mp hdiff_zero)
    have hsurj : ∀ i : b.support, ∃ r ≤ m, w r = i := by
      intro i
      by_contra! hnot
      have hconn := (TauCeti.connected_diagramGraph_cartanMatrix b) (w 0) i
      obtain ⟨n', p', hp0, hpn, _, hp_adj, _⟩ :=
        (TauCeti.isFiniteType_cartanMatrix b).exists_chain_of_reachable hconn
      have hnot_n : ¬ ∃ r ≤ m, p' n' = w r :=
        fun ⟨r, hr, he⟩ ↦ hnot r hr (he.symm.trans hpn)
      obtain ⟨t, ht_lt, ⟨r₀, hr₀, hpt⟩, hnext_not⟩ :
          ∃ t < n', (∃ r ≤ m, p' t = w r) ∧ ¬ ∃ r ≤ m, p' (t + 1) = w r := by
        by_contra! H
        have hall : ∀ t ≤ n', ∃ r ≤ m, p' t = w r := fun t ht ↦ by
          induction t with
          | zero => exact ⟨0, Nat.zero_le _, hp0⟩
          | succ t ih => exact H t (by omega) (ih (by omega))
        exact hnot_n (hall n' (le_refl n'))
      let j := p' (t + 1)
      have hp_nonneg : 0 ≤ P.pairingIn ℤ j.1 b.highestRoot :=
        b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support j.2)
      have hy_cor : P.coroot b.highestRoot =
          ∑ r ∈ Finset.range (m + 1), P.coroot (w r).1 := by
        rw [← hy_eq]; dsimp only [y]; rw [Submodule.coe_sum]; rfl
      have heval : (P.pairingIn ℤ j.1 b.highestRoot : K) =
          ∑ r ∈ Finset.range (m + 1), (P.pairingIn ℤ j.1 (w r).1 : K) := by
        change algebraMap ℤ K (P.pairingIn ℤ j.1 b.highestRoot) =
          ∑ r ∈ Finset.range (m + 1), algebraMap ℤ K (P.pairingIn ℤ j.1 (w r).1)
        rw [P.algebraMap_pairingIn, ← P.root_coroot_eq_pairing, hy_cor, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ]
      have hsumZ : P.pairingIn ℤ j.1 b.highestRoot =
          ∑ r ∈ Finset.range (m + 1), P.pairingIn ℤ j.1 (w r).1 :=
        Int.cast_injective (α := K) (by simpa only [Int.cast_sum] using heval)
      have hj_le0 :
          ∀ r ∈ Finset.range (m + 1), P.pairingIn ℤ j.1 (w r).1 ≤ 0 := fun r hr ↦
        b.pairingIn_le_zero_of_ne (fun h ↦ hnext_not ⟨r, Finset.mem_range_succ_iff.mp hr,
          Subtype.ext h⟩) j.2 (w r).2
      have hj_r0_lt : P.pairingIn ℤ j.1 (w r₀).1 < 0 := by
        have hnz : b.cartanMatrix (p' t) j ≠ 0 := hp_adj t ht_lt
        rw [hpt] at hnz
        have hnz' : b.cartanMatrix j (w r₀) ≠ 0 := fun h0 ↦
          hnz (b.cartanMatrix_apply_eq_zero_iff_symm.mp h0)
        have hle := hj_le0 r₀ (Finset.mem_range_succ_iff.mpr hr₀)
        change P.pairingIn ℤ j.1 (w r₀).1 ≠ 0 at hnz'
        omega
      have hlt_sum : P.pairingIn ℤ j.1 b.highestRoot < 0 := by
        have h1 := Finset.add_sum_erase (Finset.range (m + 1))
          (fun r ↦ P.pairingIn ℤ j.1 (w r).1) (Finset.mem_range_succ_iff.mpr hr₀)
        have hrem :
            ∑ r ∈ (Finset.range (m + 1)).erase r₀, P.pairingIn ℤ j.1 (w r).1 ≤ 0 :=
          Finset.sum_nonpos fun r hr ↦ hj_le0 r (Finset.mem_of_mem_erase hr)
        linarith
      omega
    have hedge_eq : ∀ r, r < m →
        4 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1) (P.flip.rootSpanMem ℤ (w (r + 1)).1) =
          -(ℓ r + ℓ (r + 1)) := fun r hr ↦ by
      have hform_eq : 2 * B₁.posForm y y = ℓ 0 + ℓ m := by omega
      rw [hform_y_y_exact] at hform_eq
      have hsum_eq : ∑ s ∈ Finset.range m,
          4 * B₁.posForm (P.flip.rootSpanMem ℤ (w s).1) (P.flip.rootSpanMem ℤ (w (s + 1)).1) =
          ∑ s ∈ Finset.range m, -(ℓ s + ℓ (s + 1)) := by
        rw [Finset.sum_neg_distrib]; omega
      by_contra hne
      have hlt : 4 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
          (P.flip.rootSpanMem ℤ (w (r + 1)).1) < -(ℓ r + ℓ (r + 1)) :=
        lt_of_le_of_ne (hedge_le r hr) hne
      have hsum_lt := Finset.sum_lt_sum (fun s hs ↦ hedge_le s (Finset.mem_range.mp hs))
        ⟨r, Finset.mem_range.mpr hr, hlt⟩
      omega
    have hsl : b.cartanMatrix.IsSimplyLaced := by
      rw [(TauCeti.isFiniteType_cartanMatrix b).isSimplyLaced_iff]
      intro a b' hab
      obtain ⟨ra, hra, rfl⟩ := hsurj a
      obtain ⟨rb, hrb, rfl⟩ := hsurj b'
      have hrab : ra ≠ rb := fun h ↦ hab (by rw [h])
      have hadj_pair : ∀ r, r < m →
          P.pairingIn ℤ (w r).1 (w (r + 1)).1 = -1 ∧
          P.pairingIn ℤ (w (r + 1)).1 (w r).1 = -1 := fun r hr ↦ by
        have h1 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
            (P.flip.rootSpanMem ℤ (w (r + 1)).1) = -ℓ r := by
          have hle1 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤ -ℓ r := by
            rw [htwo_form]
            have hne : (w r).1 ≠ (w (r + 1)).1 := fun h ↦ by
              have := hw_inj (by omega : r ≤ m) (by omega : r + 1 ≤ m) (Subtype.ext h); omega
            have hle0 := b.pairingIn_le_zero_of_ne hne (w r).2 (w (r + 1)).2
            have hnz : P.pairingIn ℤ (w r).1 (w (r + 1)).1 ≠ 0 := hw_adj r hr
            have hle_m1 : P.pairingIn ℤ (w r).1 (w (r + 1)).1 ≤ -1 := by omega
            have hpos := hℓ_pos r
            change P.pairingIn ℤ (w r).1 (w (r + 1)).1 * ℓ r ≤ -ℓ r
            nlinarith
          have hle2 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1) ≤ -ℓ (r + 1) := by
            have hsymm := B₁.isSymm_posForm.eq (P.flip.rootSpanMem ℤ (w r).1)
              (P.flip.rootSpanMem ℤ (w (r + 1)).1)
            rw [RingHom.id_apply] at hsymm
            rw [hsymm, htwo_form]
            have hne : (w (r + 1)).1 ≠ (w r).1 := fun h ↦ by
              have := hw_inj (by omega : r + 1 ≤ m) (by omega : r ≤ m) (Subtype.ext h); omega
            have hle0 := b.pairingIn_le_zero_of_ne hne (w (r + 1)).2 (w r).2
            have hnz : P.pairingIn ℤ (w (r + 1)).1 (w r).1 ≠ 0 := fun h0 ↦
              hw_adj r hr (b.cartanMatrix_apply_eq_zero_iff_symm.mp h0)
            have hle_m1 : P.pairingIn ℤ (w (r + 1)).1 (w r).1 ≤ -1 := by omega
            have hpos := hℓ_pos (r + 1)
            change P.pairingIn ℤ (w (r + 1)).1 (w r).1 * ℓ (r + 1) ≤ -ℓ (r + 1)
            nlinarith
          linarith [hedge_eq r hr]
        have h2 : 2 * B₁.posForm (P.flip.rootSpanMem ℤ (w (r + 1)).1)
            (P.flip.rootSpanMem ℤ (w r).1) = -ℓ (r + 1) := by
          have hsymm := B₁.isSymm_posForm.eq (P.flip.rootSpanMem ℤ (w r).1)
            (P.flip.rootSpanMem ℤ (w (r + 1)).1)
          rw [RingHom.id_apply] at hsymm
          linarith [hedge_eq r hr]
        rw [htwo_form] at h1 h2
        have hpos1 := hℓ_pos r
        have hpos2 := hℓ_pos (r + 1)
        change P.pairingIn ℤ (w r).1 (w (r + 1)).1 * ℓ r = -ℓ r at h1
        change P.pairingIn ℤ (w (r + 1)).1 (w r).1 * ℓ (r + 1) = -ℓ (r + 1) at h2
        exact ⟨by nlinarith, by nlinarith⟩
      rcases lt_trichotomy ra rb with hlt | heq | hgt
      · by_cases h1 : rb = ra + 1
        · subst h1
          obtain ⟨p1, p2⟩ := hadj_pair ra (by omega)
          change P.pairingIn ℤ (w ra).1 (w (ra + 1)).1 *
            P.pairingIn ℤ (w (ra + 1)).1 (w ra).1 ≤ 1
          rw [p1, p2]; norm_num
        · have h0 := hw_no_chord ra rb (by omega) hrb
          rw [h0, zero_mul]; norm_num
      · exact absurd heq hrab
      · by_cases h1 : ra = rb + 1
        · subst h1
          obtain ⟨p1, p2⟩ := hadj_pair rb (by omega)
          change P.pairingIn ℤ (w (rb + 1)).1 (w rb).1 *
            P.pairingIn ℤ (w rb).1 (w (rb + 1)).1 ≤ 1
          rw [p1, p2]; norm_num
        · have h0 := hw_no_chord rb ra (by omega) hra
          rw [b.cartanMatrix_apply_eq_zero_iff_symm.mp h0, zero_mul]; norm_num
    have hdeg : ∀ i : b.support,
        (TauCeti.diagramGraph b.cartanMatrix).degree i ≤ 2 := fun i ↦ by
      obtain ⟨k, hk, rfl⟩ := hsurj i
      have hsub : (TauCeti.diagramGraph b.cartanMatrix).neighborFinset (w k) ⊆
          {w (k - 1), w (k + 1)} := fun j hj ↦ by
        obtain ⟨l, hl, rfl⟩ := hsurj j
        have hadj := (TauCeti.diagramGraph_adj).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)
        have hkl : k ≠ l := fun h ↦ hadj.1 (by rw [h])
        by_cases h1 : l + 1 < k
        · exact absurd (hw_no_chord l k h1 hk) hadj.2.2
        · by_cases h2 : k + 1 < l
          · exact absurd (hw_no_chord k l h2 hl) hadj.2.1
          · have hcase : l = k - 1 ∨ l = k + 1 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hcase with rfl | rfl <;> [left; right] <;> rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact ⟨b.support.card, TauCeti.hasCartanType_A_of_isSimplyLaced_of_degree_le_two b hsl hdeg⟩

/-- Unconditional formula for the boundary simple-root sum against `Θ^∨`
(`thm:restricted-root-primitivity-minimality` (3a)): `2` in Cartan type `A_r`, and `1` otherwise. -/
theorem sum_pairingIn_highestRoot_eq_ite
    [Decidable (∃ r : ℕ, TauCeti.HasCartanType P b (.A r))] :
    ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot =
      if ∃ r : ℕ, TauCeti.HasCartanType P b (.A r) then 2 else 1 := by
  classical
  split_ifs with hA
  · exact b.sum_pairingIn_highestRoot_eq_two_iff_hasCartanType_A.mpr hA
  · by_cases hcard : 2 ≤ b.support.card
    · obtain ⟨k₀, hk₀, hpair1⟩ := b.exists_support_pairingIn_highestRoot_eq_one hcard
      have hnonneg : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ k b.highestRoot := fun k hk ↦
        b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support hk)
      have hge1 : 1 ≤ ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot := by
        calc (1 : ℤ) = P.pairingIn ℤ k₀ b.highestRoot := hpair1.symm
          _ ≤ ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot :=
              Finset.single_le_sum hnonneg hk₀
      have hle2 : ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot ≤ 2 := by
        obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
        have hsum2 : ∑ k ∈ b.support, (f k : ℤ) * P.pairingIn ℤ k b.highestRoot = 2 := by
          have h2 : P.pairingIn ℤ b.highestRoot b.highestRoot = 2 :=
            P.pairingIn_same ℤ b.highestRoot
          rwa [P.pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (f k : ℤ))
            (by simpa [natCast_zsmul] using hf_eq)] at h2
        calc ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot
            ≤ ∑ k ∈ b.support, (f k : ℤ) * P.pairingIn ℤ k b.highestRoot :=
              Finset.sum_le_sum fun k hk ↦ le_mul_of_one_le_left (hnonneg k hk)
                (by exact_mod_cast hf_pos k hk)
          _ = 2 := hsum2
      have hne2 : ∑ k ∈ b.support, P.pairingIn ℤ k b.highestRoot ≠ 2 := fun h2 ↦
        hA (b.sum_pairingIn_highestRoot_eq_two_iff_hasCartanType_A.mp h2)
      omega
    · exfalso
      have hpos := Finset.card_pos.mpr b.support_nonempty
      have hcard1 : b.support.card = 1 := by omega
      have hsl : b.cartanMatrix.IsSimplyLaced := by
        rw [(TauCeti.isFiniteType_cartanMatrix b).isSimplyLaced_iff]
        intro i j hij
        exfalso
        have huniq : ∀ x y : b.support, x = y :=
          Fintype.card_le_one_iff.mp (by rw [Fintype.card_coe]; omega)
        exact hij (huniq i j)
      have hdeg : ∀ i : b.support,
          (TauCeti.diagramGraph b.cartanMatrix).degree i ≤ 2 := fun i ↦ by
        have hlt := (TauCeti.diagramGraph b.cartanMatrix).degree_lt_card_verts i
        rw [Fintype.card_coe, hcard1] at hlt
        omega
      exact hA ⟨b.support.card,
        TauCeti.hasCartanType_A_of_isSimplyLaced_of_degree_le_two b hsl hdeg⟩

omit [P.IsRootSystem] in
/-- Boundary simple-root sum in the restricted root system `(P_{Φ̄}, B̄)`
(`thm:restricted-root-primitivity-minimality` (3a)): `∑_{v ∈ Δ̄} ⟨v, Θ̄^∨⟩_ℤ` equals
`2` if `P_{Φ̄}` is reduced of Cartan type `A_r`, and `1` otherwise. -/
theorem sum_pairingIn_restrictedSimpleBase_highestRestrictedRoot {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    [Decidable ((P.restrictedRootPairing hnorm).IsReduced ∧
      ∃ r : ℕ, TauCeti.HasCartanType (P.restrictedRootPairing hnorm).indivisiblePairing
        (b.restrictedSimpleBase hnorm hsplit) (.A r))] :
    let PR := P.restrictedRootPairing hnorm
    let bInd := b.restrictedSimpleBase hnorm hsplit
    let Θv : P.restrictedRootSet σ :=
      ⟨P.restrictedRoot σ b.highestRoot,
        mem_restrictedRootSet_iff.mpr
          ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩
    ∑ v ∈ bInd.support, PR.pairingIn ℤ v.1 Θv =
      if PR.IsReduced ∧ ∃ r : ℕ, TauCeti.HasCartanType PR.indivisiblePairing bInd (.A r)
        then 2 else 1 := by
  classical
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let Qunm := PR.unmultipliablePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot,
      mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘ_unm : PR.IsUnmultipliableRoot Θv :=
    b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne
  let Θu : PR.unmultipliableRoots := ⟨Θv, PR.mem_unmultipliableRoots.mpr hΘ_unm⟩
  have : Nonempty PR.unmultipliableRoots := ⟨Θu⟩
  let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  have hΘ_eq_unm : bUnm.highestRoot = Θu :=
    Subtype.ext (Subtype.ext (b.highestRoot_unmultipliableSimpleBase_eq hnorm hsplit hne))
  have : Nonempty PR.indivisibleRoots :=
    ⟨⟨⟨P.restrictedRoot σ hne.choose,
        mem_restrictedRootSet_iff.mpr ⟨hne.choose,
          P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hne.choose_spec).2, rfl⟩⟩,
      PR.mem_indivisibleRoots.mpr
        (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
          (by rw [restrictedSimpleSet_def]; exact ⟨hne.choose, hne.choose_spec, rfl⟩))⟩⟩
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  by_cases hred : PR.IsReduced
  · have hiff : (PR.IsReduced ∧ ∃ r : ℕ, TauCeti.HasCartanType Qind bInd (.A r)) ↔
        (∃ r : ℕ, TauCeti.HasCartanType Qind bInd (.A r)) := and_iff_right hred
    dsimp only [PR, bInd, Θv]
    change _ = if PR.IsReduced ∧ ∃ r : ℕ, TauCeti.HasCartanType Qind bInd (.A r) then 2 else 1
    rw [if_congr hiff rfl rfl]
    have hΘ_ind : PR.IsIndivisibleRoot Θv := by
      rw [← PR.mem_indivisibleRoots, PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred]
      exact Set.mem_univ _
    let Θi : PR.indivisibleRoots := ⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_ind⟩
    have hΘ_ind_eq : bInd.highestRoot = Θi := by
      have hb_unm : PR.IsUnmultipliableRoot bInd.highestRoot.1 := by
        rw [← PR.mem_unmultipliableRoots, PR.isReduced_iff_unmultipliableRoots_eq_univ.mp hred]
        exact Set.mem_univ _
      let b_u : PR.unmultipliableRoots :=
        ⟨bInd.highestRoot.1, PR.mem_unmultipliableRoots.mpr hb_unm⟩
      have hcone1 := bInd.root_highestRoot_sub_mem_posRootCone Θi
      have hcone2 :
          Qind.root Θi - Qind.root bInd.highestRoot ∈ TauCeti.posRootCone Qind bInd := by
        have h2 := bUnm.root_highestRoot_sub_mem_posRootCone b_u
        obtain ⟨c, hc⟩ := (TauCeti.mem_posRootCone Qunm bUnm).mp h2
        have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hc
        rw [Submodule.coe_sub, PR.unmultipliablePairing_root, PR.unmultipliablePairing_root,
          show (bUnm.highestRoot : PR.unmultipliableRoots).1 = Θv from
            congrArg Subtype.val hΘ_eq_unm,
          Submodule.coe_sum, P.coe_restrictedRootPairing_root hnorm,
          P.coe_restrictedRootPairing_root hnorm] at hval
        have hsub : Qind.root Θi - Qind.root bInd.highestRoot =
            ∑ u ∈ bUnm.support, c u • Qind.root ⟨u.1, by
              rw [PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred]; exact Set.mem_univ _⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_sub, Submodule.coe_sum, PR.indivisiblePairing_root,
            PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm,
            P.coe_restrictedRootPairing_root hnorm, hval]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [AddSubmonoidClass.coe_nsmul, AddSubmonoidClass.coe_nsmul,
            PR.unmultipliablePairing_root, PR.indivisiblePairing_root]
        rw [hsub]
        refine sum_mem fun u hu ↦ nsmul_mem
          (TauCeti.root_mem_posRootCone_of_mem_posRoots Qind bInd
            ((TauCeti.mem_posRoots Qind bInd _).mpr (bInd.isPos_of_mem_support ?_))) _
        rw [b.mem_support_restrictedSimpleBase hnorm hsplit]
        obtain ⟨v, hv⟩ := (b.mem_support_unmultipliableSimpleBase hnorm hsplit u).mp hu
        have hrt := b.unmultipliableSimpleMap_root hnorm hsplit v
        have hvm : ¬ PR.IsMultipliableRoot v.1.1 := fun hm ↦ by
          obtain ⟨z, hz⟩ := PR.isMultipliableRoot_iff.mp hm
          have hz_mem : z ∈ PR.indivisibleRoots :=
            (PR.isReduced_iff_indivisibleRoots_eq_univ.mp hred).symm ▸ Set.mem_univ z
          exact (PR.not_isIndivisibleRoot_iff.mpr (PR.isDivisibleRoot_iff.mpr ⟨v.1.1, hz⟩))
            (PR.mem_indivisibleRoots.mp hz_mem)
        split_ifs at hrt with hm
        · exact absurd hm hvm
        have hu_eq : u.1 = v.1.1 := by
          rw [← hv]
          exact Subtype.ext (by
            have h1 := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
            rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
              P.coe_restrictedRootPairing_root hnorm] at h1
            exact h1)
        rw [hu_eq]
        exact (b.mem_support_restrictedSimpleBase hnorm hsplit v.1).mp v.2
      have h0 := TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone Qind bInd hcone1 hcone2 (by abel)
      have hv0 := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) (sub_eq_zero.mp h0)
      rw [PR.indivisiblePairing_root, PR.indivisiblePairing_root,
        P.coe_restrictedRootPairing_root hnorm, P.coe_restrictedRootPairing_root hnorm] at hv0
      exact Subtype.ext (Subtype.ext hv0)
    have hsum := bInd.sum_pairingIn_highestRoot_eq_ite
    rw [hΘ_ind_eq] at hsum
    simpa only [PR, Qind, bInd, Θi, Θv,
      (P.restrictedRootPairing hnorm).indivisiblePairing_pairingIn] using hsum
  · dsimp only [PR, bInd, Θv]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hred h.1)]
    obtain ⟨i₀, hi₀_split, hi₀_pair⟩ :=
      ((b.not_isReduced_restrictedRootPairing_iff hnorm hsplit).out 1 2).mp hred
    have hi₀_nf : i₀ ∈ P.nonFixedRoots σ :=
      P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi₀_split).2
    let vi : bInd.support := ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hi₀_split⟩
    have hvi_mult : PR.IsMultipliableRoot vi.1.1 := b.splitSimple_isMultipliableRoot hnorm hsplit
      hi₀_split ((P.two_smul_restrictedRoot_mem_iff hnorm hi₀_nf).mpr hi₀_pair)
    by_cases hcard1 : bInd.support.card = 1
    · obtain ⟨v, hv_supp, -, hv_pair⟩ :=
        b.exists_support_pairingIn_restrictedRoot_highestRoot_eq_one hnorm hsplit hne (Or.inl hred)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have hva : v = a := Finset.mem_singleton.mp (ha ▸ hv_supp)
      rw [ha, Finset.sum_singleton, ← hva]
      exact hv_pair
    · have hcard2 : 2 ≤ bInd.support.card := by
        have hpos := Finset.card_pos.mpr bInd.support_nonempty
        omega
      obtain ⟨htype, e_ind, he_ind, hev_ind⟩ :=
        b.restrictedSimpleBase_type_of_isMultipliableRoot hnorm hsplit hne hvi_mult
      have hBr : ∃ r : ℕ, 2 ≤ r ∧ TauCeti.classifiedDynkinType bInd = .B r := by
        rcases htype with hA1 | hB
        · exfalso
          have hcard : bInd.support.card = (TauCeti.classifiedDynkinType bInd).rank :=
            (TauCeti.rank_classifiedDynkinType bInd).symm
          rw [hA1] at hcard; simp at hcard; omega
        · exact hB
      obtain ⟨r, hr, hBr⟩ := hBr
      have hrank : (TauCeti.classifiedDynkinType bInd).rank = r := by rw [hBr]; rfl
      have hcm_B (a c : ℕ) (ha : a < (TauCeti.classifiedDynkinType bInd).rank)
          (hc : c < (TauCeti.classifiedDynkinType bInd).rank) :
          (TauCeti.classifiedDynkinType bInd).cartanMatrix ⟨a, ha⟩ ⟨c, hc⟩ =
            (CartanMatrix.B r) ⟨a, by rwa [← hrank]⟩ ⟨c, by rwa [← hrank]⟩ := by
        generalize (TauCeti.classifiedDynkinType bInd) = t at hBr ha hc hrank ⊢
        subst hBr; rw [TauCeti.DynkinType.cartanMatrix_B]; rfl
      have hnot_A : ¬ ∃ s : ℕ, TauCeti.HasCartanType Qunm bUnm (.A s) := by
        rintro ⟨s, hAs⟩
        have hsl_unm : bUnm.cartanMatrix.IsSimplyLaced :=
          (TauCeti.HasCartanType.isSimplyLaced_iff hAs).mpr
            (Or.inl (TauCeti.DynkinType.isSimplyLaced_A s))
        let u₁ : bInd.support := e_ind.symm ⟨r - 2, by rw [hrank]; omega⟩
        have hu1_ne : u₁ ≠ vi := fun h ↦ by
          have := congrArg e_ind h
          have he1 : (e_ind u₁).1 = r - 2 := by simp [u₁]
          rw [this, hev_ind, hrank] at he1
          omega
        have hu1_nmult : ¬ PR.IsMultipliableRoot u₁.1.1 := fun hm ↦ hu1_ne <|
          b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit hne hm hvi_mult
        let fu1 := b.unmultipliableSimpleMap hnorm hsplit u₁
        let fvi := b.unmultipliableSimpleMap hnorm hsplit vi
        have hf_ne : fu1 ≠ fvi := fun h ↦
          hu1_ne (b.unmultipliableSimpleMap_injective hnorm hsplit h)
        have hcm_ind : bInd.cartanMatrix u₁ vi = -2 := by
          rw [he_ind u₁ vi, Equiv.apply_symm_apply]
          have hev' : e_ind vi = ⟨r - 1, by rw [hrank]; omega⟩ :=
            Fin.ext (hev_ind.trans (congrArg (· - 1) hrank))
          rw [hev', hcm_B (r - 2) (r - 1) (by rw [hrank]; omega) (by rw [hrank]; omega),
            CartanMatrix.B, Matrix.of_apply]
          have hne' : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [hne', show r - 2 + 1 = r - 1 by omega]
        have hfu1_supp : fu1 ∈ bUnm.support :=
          (b.mem_support_unmultipliableSimpleBase hnorm hsplit fu1).mpr ⟨u₁, rfl⟩
        have hfvi_supp : fvi ∈ bUnm.support :=
          (b.mem_support_unmultipliableSimpleBase hnorm hsplit fvi).mpr ⟨vi, rfl⟩
        have hcm_ind2 : bInd.cartanMatrix vi u₁ = -1 := by
          rw [he_ind vi u₁, Equiv.apply_symm_apply]
          have hev' : e_ind vi = ⟨r - 1, by rw [hrank]; omega⟩ :=
            Fin.ext (hev_ind.trans (congrArg (· - 1) hrank))
          rw [hev', hcm_B (r - 1) (r - 2) (by rw [hrank]; omega) (by rw [hrank]; omega),
            CartanMatrix.B, Matrix.of_apply]
          have hne' : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨r - 2, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          simp [hne', show ¬ (r - 1) + 1 = r - 2 by omega, show r - 2 + 1 = r - 1 by omega]
        have hfvi_eq : (Qunm.root fvi : M) = (2 : K) • (Qind.root vi.1 : M) := by
          have hrt := b.unmultipliableSimpleMap_root hnorm hsplit vi
          dsimp only [PR] at hvi_mult
          simp only [hvi_mult, ↓reduceIte] at hrt
          change (PR.unmultipliablePairing.root
            (b.unmultipliableSimpleMap hnorm hsplit vi) : M) =
            (2 : K) • (PR.indivisiblePairing.root vi.1 : M)
          rw [PR.indivisiblePairing_root]
          exact congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
        have hfu1_eq : (Qunm.root fu1 : M) = (Qind.root u₁.1 : M) := by
          have hrt := b.unmultipliableSimpleMap_root hnorm hsplit u₁
          dsimp only [PR] at hu1_nmult
          simp only [hu1_nmult, ↓reduceIte] at hrt
          change (PR.unmultipliablePairing.root
            (b.unmultipliableSimpleMap hnorm hsplit u₁) : M) =
            (PR.indivisiblePairing.root u₁.1 : M)
          rw [PR.indivisiblePairing_root]
          exact congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
        have hfu1_cor : Qunm.coroot fu1 = Qind.coroot u₁.1 := by
          have hrt := b.unmultipliableSimpleMap_root hnorm hsplit u₁
          dsimp only [PR] at hu1_nmult
          simp only [hu1_nmult, ↓reduceIte] at hrt
          have heq_idx : fu1.1 = u₁.1.1 := by
            apply Subtype.ext
            have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
            rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
              P.coe_restrictedRootPairing_root hnorm] at hval
            exact hval
          rw [PR.unmultipliablePairing_coroot, PR.indivisiblePairing_coroot, heq_idx]
        have hf_pair_2 : Qunm.pairingIn ℤ fvi fu1 = -2 := by
          apply Int.cast_injective (α := K)
          simp only [← Int.coe_castRingHom, ← algebraMap_int_eq]
          have hcm_val : (algebraMap ℤ K) (Qind.pairingIn ℤ vi.1 u₁.1) =
              P.toLinearMap (Qind.root vi.1 : M) (Qind.coroot u₁.1 : N) := by
            rw [Qind.algebraMap_pairingIn ℤ, ← Qind.root_coroot_eq_pairing,
              PR.indivisiblePairing_toLinearMap, P.restrictedRootPairing_toLinearMap_apply hnorm]
          rw [Qunm.algebraMap_pairingIn ℤ, ← Qunm.root_coroot_eq_pairing,
            PR.unmultipliablePairing_toLinearMap, P.restrictedRootPairing_toLinearMap_apply hnorm,
            hfvi_eq, hfu1_cor, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hcm_val]
          have hcm' : Qind.pairingIn ℤ vi.1 u₁.1 = -1 := hcm_ind2
          rw [hcm', algebraMap_int_eq]; norm_num
        have hf_pair_1 : Qunm.pairingIn ℤ fu1 fvi = -1 := by
          have h2 : 2 * Qunm.pairingIn ℤ fu1 fvi = Qind.pairingIn ℤ u₁.1 vi.1 := by
            apply Int.cast_injective (α := K)
            simp only [Int.cast_mul, Int.cast_ofNat, ← Int.coe_castRingHom, ← algebraMap_int_eq]
            have hcor2_val : (Qind.coroot vi.1 : N) = (2 : K) • (Qunm.coroot fvi : N) := by
              have : HasUniqueDiv (P.antiFixedWeightSubmodule σ) := .of_isTorsionFree K _
              have : HasUniqueDiv (P.antiFixedCoweightSubmodule σ) := .of_isTorsionFree K _
              have hrt := b.unmultipliableSimpleMap_root hnorm hsplit vi
              dsimp only [PR] at hvi_mult
              simp only [hvi_mult, ↓reduceIte] at hrt
              have hrt' : PR.root fvi.1 = (2 : K) • PR.root vi.1.1 := by
                dsimp only [PR, fvi]
                rw [← (P.restrictedRootPairing hnorm).unmultipliablePairing_root, hrt]
              have hc : PR.coroot vi.1.1 = (2 : K) • PR.coroot fvi.1 :=
                PR.coroot_eq_smul_coroot_iff.mpr hrt'
              have hc2 := congrArg (Subtype.val : P.antiFixedCoweightSubmodule σ → N) hc
              rw [SetLike.val_smul] at hc2
              dsimp only [Qind, Qunm]
              rw [PR.indivisiblePairing_coroot, PR.unmultipliablePairing_coroot]
              exact hc2
            rw [Qunm.algebraMap_pairingIn ℤ, Qind.algebraMap_pairingIn ℤ,
              ← Qunm.root_coroot_eq_pairing, ← Qind.root_coroot_eq_pairing,
              PR.unmultipliablePairing_toLinearMap, PR.indivisiblePairing_toLinearMap,
              P.restrictedRootPairing_toLinearMap_apply hnorm,
              P.restrictedRootPairing_toLinearMap_apply hnorm, hfu1_eq, hcor2_val,
              map_smul, smul_eq_mul]
          have hcm' : Qind.pairingIn ℤ u₁.1 vi.1 = -2 := hcm_ind
          omega
        have hle1 := ((TauCeti.isFiniteType_cartanMatrix bUnm).isSimplyLaced_iff.mp hsl_unm)
          ⟨fu1, hfu1_supp⟩ ⟨fvi, hfvi_supp⟩ (fun h ↦ hf_ne (congrArg Subtype.val h))
        change Qunm.pairingIn ℤ fu1 fvi * Qunm.pairingIn ℤ fvi fu1 ≤ 1 at hle1
        rw [hf_pair_1, hf_pair_2] at hle1
        omega
      have hsum_unm := bUnm.sum_pairingIn_highestRoot_eq_ite
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_A h)), hΘ_eq_unm] at hsum_unm
      have hcard_unm : 2 ≤ bUnm.support.card := by
        have hinj : Function.Injective (fun v : bInd.support ↦
            b.unmultipliableSimpleMap hnorm hsplit v) :=
          b.unmultipliableSimpleMap_injective hnorm hsplit
        have hle : bInd.support.attach.card ≤ bUnm.support.card :=
          Finset.card_le_card_of_injOn
            (fun v ↦ b.unmultipliableSimpleMap hnorm hsplit v)
            (fun v _ ↦ (b.mem_support_unmultipliableSimpleBase hnorm hsplit _).mpr ⟨v, rfl⟩)
            (fun v₁ _ v₂ _ h ↦ hinj h)
        rw [Finset.card_attach] at hle
        exact hcard2.trans hle
      have hΘ_not_unm : Θu ∉ bUnm.support := fun h ↦ by
        have h1 := bUnm.height_one_of_mem_support (hΘ_eq_unm ▸ h)
        obtain ⟨f, hf_pos, hf_eq⟩ := bUnm.exists_root_highestRoot_eq_sum_nat
        have h2 : 2 ≤ bUnm.height bUnm.highestRoot := by
          rw [bUnm.height_eq_sum (f := fun k ↦ (f k : ℤ)) (by simp [hf_eq, natCast_zsmul])]
          calc (2 : ℤ) ≤ bUnm.support.card := by exact_mod_cast hcard_unm
            _ = ∑ _ ∈ bUnm.support, (1 : ℤ) := by simp
            _ ≤ ∑ k ∈ bUnm.support, (f k : ℤ) :=
                Finset.sum_le_sum fun k hk ↦ by exact_mod_cast hf_pos k hk
        omega
      have hvi_pair0 : PR.pairingIn ℤ vi.1 Θv = 0 := by
        let fu0 := b.unmultipliableSimpleMap hnorm hsplit vi
        have hfu0_supp : fu0 ∈ bUnm.support :=
          (b.mem_support_unmultipliableSimpleBase hnorm hsplit fu0).mpr ⟨vi, rfl⟩
        have hrt := b.unmultipliableSimpleMap_root hnorm hsplit vi
        dsimp only [PR] at hvi_mult
        simp only [hvi_mult, ↓reduceIte] at hrt
        have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
        rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
          SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm] at hval
        have h2p : Qunm.pairingIn ℤ fu0 Θu = 2 * PR.pairingIn ℤ vi.1 Θv := by
          apply Int.cast_injective (α := K)
          simp only [Int.cast_mul, Int.cast_ofNat, ← Int.coe_castRingHom, ← algebraMap_int_eq]
          dsimp only [Qunm, fu0]
          rw [PR.unmultipliablePairing.algebraMap_pairingIn ℤ, PR.algebraMap_pairingIn ℤ,
            ← PR.unmultipliablePairing.root_coroot_eq_pairing, ← PR.root_coroot_eq_pairing,
            PR.unmultipliablePairing_toLinearMap, PR.unmultipliablePairing_coroot,
            P.restrictedRootPairing_toLinearMap_apply hnorm,
            P.restrictedRootPairing_toLinearMap_apply hnorm, PR.unmultipliablePairing_root,
            P.coe_restrictedRootPairing_root hnorm, P.coe_restrictedRootPairing_root hnorm,
            hval, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have h01 := bUnm.pairingIn_highestRoot_right_eq_zero_or_eq_one
          (bUnm.isPos_of_mem_support hfu0_supp)
          (fun h ↦ hΘ_not_unm (hΘ_eq_unm ▸ (h ▸ hfu0_supp)))
        rw [hΘ_eq_unm] at h01
        rcases h01 with h0 | h1
        · have h0' : Qunm.pairingIn ℤ fu0 Θu = 0 := h0
          rw [h0'] at h2p
          omega
        · have h1' : Qunm.pairingIn ℤ fu0 Θu = 1 := h1
          rw [h1'] at h2p
          omega
      have hterm_eq : ∀ v : bInd.support,
          PR.pairingIn ℤ v.1.1 Θv =
            Qunm.pairingIn ℤ (b.unmultipliableSimpleMap hnorm hsplit v) Θu := fun v ↦ by
        by_cases hv_vi : v = vi
        · subst hv_vi
          rw [hvi_pair0]
          have hrt := b.unmultipliableSimpleMap_root hnorm hsplit vi
          dsimp only [PR] at hvi_mult
          simp only [hvi_mult, ↓reduceIte] at hrt
          have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
          rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
            SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm] at hval
          have h2p : Qunm.pairingIn ℤ (b.unmultipliableSimpleMap hnorm hsplit vi) Θu =
              2 * PR.pairingIn ℤ vi.1 Θv := by
            apply Int.cast_injective (α := K)
            simp only [Int.cast_mul, Int.cast_ofNat, ← Int.coe_castRingHom, ← algebraMap_int_eq]
            dsimp only [Qunm]
            rw [PR.unmultipliablePairing.algebraMap_pairingIn ℤ, PR.algebraMap_pairingIn ℤ,
              ← PR.unmultipliablePairing.root_coroot_eq_pairing, ← PR.root_coroot_eq_pairing,
              PR.unmultipliablePairing_toLinearMap, PR.unmultipliablePairing_coroot,
              P.restrictedRootPairing_toLinearMap_apply hnorm,
              P.restrictedRootPairing_toLinearMap_apply hnorm, PR.unmultipliablePairing_root,
              P.coe_restrictedRootPairing_root hnorm, P.coe_restrictedRootPairing_root hnorm,
              hval, map_smul, LinearMap.smul_apply, smul_eq_mul]
          omega
        · have hv_nmult : ¬ PR.IsMultipliableRoot v.1.1 := fun hm ↦ hv_vi <|
            b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit hne hm hvi_mult
          have hrt := b.unmultipliableSimpleMap_root hnorm hsplit v
          dsimp only [PR] at hv_nmult
          simp only [hv_nmult, ↓reduceIte] at hrt
          have heq_idx : (b.unmultipliableSimpleMap hnorm hsplit v).1 = v.1.1 := by
            apply Subtype.ext
            have hval := congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) hrt
            rw [PR.unmultipliablePairing_root, P.coe_restrictedRootPairing_root hnorm,
              P.coe_restrictedRootPairing_root hnorm] at hval
            exact hval
          change PR.pairingIn ℤ v.1.1 Θu.1 =
            PR.unmultipliablePairing.pairingIn ℤ (b.unmultipliableSimpleMap hnorm hsplit v) Θu
          rw [← heq_idx, PR.unmultipliablePairing_pairingIn]
      calc ∑ v ∈ bInd.support, PR.pairingIn ℤ v.1 Θv
          = ∑ v : bInd.support, PR.pairingIn ℤ v.1.1 Θv :=
              (Finset.sum_coe_sort bInd.support (fun v ↦ PR.pairingIn ℤ v.1 Θv)).symm
        _ = ∑ v : bInd.support,
              Qunm.pairingIn ℤ (b.unmultipliableSimpleMap hnorm hsplit v) Θu :=
              Finset.sum_congr rfl fun v _ ↦ hterm_eq v
        _ = ∑ u ∈ bUnm.support, Qunm.pairingIn ℤ u Θu := by
              rw [← Finset.sum_coe_sort bUnm.support]
              refine Finset.sum_bij (fun v _ ↦ ⟨b.unmultipliableSimpleMap hnorm hsplit v,
                (b.mem_support_unmultipliableSimpleBase hnorm hsplit _).mpr ⟨v, rfl⟩⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun v₁ _ v₂ _ h ↦ b.unmultipliableSimpleMap_injective hnorm hsplit
                  (congrArg Subtype.val h))
                (fun u _ ↦ by
                  obtain ⟨v, hv⟩ :=
                    (b.mem_support_unmultipliableSimpleBase hnorm hsplit u.1).mp u.2
                  exact ⟨v, Finset.mem_univ _, Subtype.ext hv⟩)
                (fun _ _ ↦ rfl)
        _ = 1 := hsum_unm

end BoundaryPairing

section ParabolicShift

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} (b : P.Base)

/-- **Vanishing of `⟨2ρ_{Δ₀}, Θ̄^∨⟩`**
(`thm:restricted-root-primitivity-minimality` (3b)):
twice the compact Levi Weyl vector `2ρ_{Δ₀}` evaluates to `0` on `Θ̄^∨`. -/
theorem toLinearMap_twoLeviWeylVector_restrictedCoroot_eq_zero {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) :
    P.toLinearMap (b.twoLeviWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot) = 0 := by
  have hinv := ((b.isSplitInvolution_def σ).mp hsplit).1
  have hfix : σ.weightEquiv (b.twoLeviWeylVector (b.compactSimpleSubtype σ)) =
      b.twoLeviWeylVector (b.compactSimpleSubtype σ) := by
    rw [twoLeviWeylVector_def, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_levi := ((b.mem_leviPosRootsFinset _ _).mp hi |> (b.mem_leviPosRoots).mp).2
    have hsub : Subtype.val '' b.compactSimpleSubtype σ = b.compactSimpleSet σ := by
      ext k; simp [b.mem_compactSimpleSet, b.mem_compactSimpleSubtype, and_comm]
    rw [hsub, P.mem_leviSet_iff] at hi_levi
    have hle : span ℤ (P.root '' b.compactSimpleSet σ) ≤
        LinearMap.ker ((σ.weightEquiv.toLinearMap - LinearMap.id).restrictScalars ℤ) := by
      rw [Submodule.span_le]
      rintro x ⟨k, hk, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.restrictScalars_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearEquiv.coe_toLinearMap, Equiv.weightEquiv_apply,
        Hom.root_weightMap_apply P P k σ.toHom, (b.mem_compactSimpleSet.mp hk).2, sub_self]
    have hker := hle hi_levi
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, sub_eq_zero] at hker
    exact hker
  have hanti : σ.coweightEquiv (P.restrictedCoroot σ b.highestRoot) =
      -P.restrictedCoroot σ b.highestRoot :=
    P.mem_antiFixedCoweightSubmodule.mp
      (P.restrictedCoroot_mem_antiFixedCoweightSubmodule hinv b.highestRoot)
  have hneg : P.toLinearMap (b.twoLeviWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot) =
      -P.toLinearMap (b.twoLeviWeylVector (b.compactSimpleSubtype σ))
        (P.restrictedCoroot σ b.highestRoot) := by
    have htr := σ.toLinearMap_weightEquiv (b.twoLeviWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot)
    rw [hfix, hanti, map_neg] at htr
    exact htr
  exact CharZero.eq_neg_self_iff.mp hneg

/-- **Parabolic Weyl shift identity (`thm:restricted-root-primitivity-minimality` (3b))**:
`⟨κ, Θ̄^∨⟩ = ⟨2ρ, Θ̄^∨⟩` where `κ = 2ρ - 2ρ_{Δ₀}` is the sum of
positive roots outside `Δ₀`. -/
theorem toLinearMap_twoParabolicWeylVector_restrictedCoroot {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) :
    P.toLinearMap (b.twoParabolicWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot) =
      P.toLinearMap (TauCeti.twoWeylVector P b) (P.restrictedCoroot σ b.highestRoot) := by
  rw [b.twoParabolicWeylVector_eq_sub, map_sub, LinearMap.sub_apply,
    b.toLinearMap_twoLeviWeylVector_restrictedCoroot_eq_zero hsplit, sub_zero]

/-- Vanishing of `⟨ρ_{Δ₀}, Θ̄^∨⟩`
(`thm:restricted-root-primitivity-minimality` (3b)). -/
theorem toLinearMap_leviWeylVector_restrictedCoroot_eq_zero {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) :
    P.toLinearMap (b.leviWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot) = 0 := by
  rw [leviWeylVector_def, map_smul, LinearMap.smul_apply,
    b.toLinearMap_twoLeviWeylVector_restrictedCoroot_eq_zero hsplit, smul_zero]

/-- Half-sum form of the parabolic Weyl shift `⟨ρ_P, Θ̄^∨⟩ = ⟨ρ, Θ̄^∨⟩`
(`thm:restricted-root-primitivity-minimality` (3b)). -/
theorem toLinearMap_parabolicWeylVector_restrictedCoroot {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) :
    P.toLinearMap (b.parabolicWeylVector (b.compactSimpleSubtype σ))
      (P.restrictedCoroot σ b.highestRoot) =
      P.toLinearMap (TauCeti.weylVector P b) (P.restrictedCoroot σ b.highestRoot) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [b.parabolicWeylVector_eq_sub, map_sub, LinearMap.sub_apply,
    b.toLinearMap_leviWeylVector_restrictedCoroot_eq_zero hsplit, sub_zero]

end ParabolicShift

end Base

end RootPairing
