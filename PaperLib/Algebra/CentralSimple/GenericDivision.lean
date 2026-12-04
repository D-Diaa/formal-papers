module

public import PaperLib.Algebra.CentralSimple.CyclicHahnStep
public import PaperLib.Algebra.CentralSimple.InvolutionIndex

import TauCeti.Algebra.BrauerGroup.Division

/-!
# Generic Cyclic and Hahn-Series Division Algebras of Prescribed Index and Period

Building on the unconditional Merkurjev--Hahn cyclic division algebra step in
`PaperLib.Algebra.CentralSimple.CyclicHahnStep`, this module proves the independent tuple
index-sum theorem (`\label{thm:csa-existence-of-disjoint-algebras}`), the prescribed-index/period
division algebra existence theorem with universal tensor-division stability
(`\label{thm:csa-existence-of-division}`), the unitary diagonal Hermitian involution-index
anisotropy bridge (`\label{prop:csa-unitary-hermitian-anisotropic}`), and active `[Nontrivial]`
witnesses.

## Main declarations

* `TauCeti.Algebra.exists_centralDivisionRing_tuple_index_sum`: finite tuple of central division
  algebras realizing `BrauerGroup.index (∏ i, [A i] ^ e i) = ∏ i, n i / gcd (n i) |e i|`.
* `TauCeti.Algebra.exists_centralDivisionRing_index_exp_tensor_divisionRing`: central division
  algebra of prescribed index `n` and period `d` remaining a division algebra after tensoring
  with any central division `k`-algebra.
* `TauCeti.Algebra.involutionIndex_matrix_hermitianDiag_eq_zero_of_isUnitaryInvolution`,
  `TauCeti.Algebra.involutionIndex_matrix_hermitianDiag_eq_zero_of_hermitianForm`: unitary
  diagonal Hermitian involution-index anisotropy bridge.
* `TauCeti.Algebra.exists_centralDivisionRing_index_four_orderOf_two_rat`,
  `TauCeti.BrauerGroup.index_eq_one_of_orderOf_eq_one`: active `[Nontrivial]` witnesses.
-/

open scoped TensorProduct

universe u

namespace TauCeti.Algebra

/-! ### 1. Prescribed index/period and independent tuple index theorems -/

section PrescribedIndexPeriod

private structure DivCSABundle (K : Type u) [Field K] : Type (u + 1) where
  carrier : Type u
  div : DivisionRing carrier
  alg : Algebra K carrier
  cent : Algebra.IsCentral K carrier
  fin : FiniteDimensional K carrier

private lemma divCSABundle_mk_deg_eq {K : Type u} [Field K] {b₁ b₂ : DivCSABundle K}
    (h : b₁ = b₂) :
    (let _ := b₁.div; let _ := b₁.alg; let _ := b₁.cent; let _ := b₁.fin
     BrauerGroup.mk (CSA.of K b₁.carrier)) =
      (let _ := b₂.div; let _ := b₂.alg; let _ := b₂.cent; let _ := b₂.fin
       BrauerGroup.mk (CSA.of K b₂.carrier)) ∧
    (let _ := b₁.div; let _ := b₁.alg; let _ := b₁.cent; let _ := b₁.fin
     deg K b₁.carrier) =
      (let _ := b₂.div; let _ := b₂.alg; let _ := b₂.cent; let _ := b₂.fin
       deg K b₂.carrier) := by
  subst h; exact ⟨rfl, rfl⟩

private lemma one_lt_div_gcd {n d : ℕ} (hn : 0 < n) (hd0 : d < n) (hdn : 0 < d) :
    1 < n / Nat.gcd n d := by
  have hg_pos : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
  have hg_lt : Nat.gcd n d < n := lt_of_le_of_lt (Nat.gcd_le_right n hdn) hd0
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_left n d
  rw [Nat.div_eq_of_eq_mul_left hg_pos (hq.trans (mul_comm _ q))]
  rcases q with _ | _ | q
  · rw [mul_zero] at hq; exact absurd hq hn.ne'
  · simp only [Nat.zero_add, mul_one] at hq; omega
  · omega

private lemma one_lt_prod_div_gcd {r : ℕ} {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) (j : Fin r)
    {e : Fin r → ℤ} {d : ℕ} (hd0 : d < n j) (hdn : 0 < d) (hej : (e j).natAbs = d) :
    1 < ∏ i : Fin r, n i / Nat.gcd (n i) (e i).natAbs := by
  have hlt : 1 < n j / Nat.gcd (n j) d := one_lt_div_gcd (hn j) hd0 hdn
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun i : Fin r ↦ n i / Nat.gcd (n i) (e i).natAbs) (Finset.mem_univ j)
  have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase j, n i / Nat.gcd (n i) (e i).natAbs :=
    Finset.one_le_prod fun i _ ↦
      Nat.div_pos (Nat.gcd_le_left _ (hn i)) (Nat.gcd_pos_of_pos_left _ (hn i))
  rw [← hsplit, hej]
  exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hrest)

private lemma exists_centralDivisionRing_tuple_index_tensor (k : Type u) [Field k] :
    ∀ (r : ℕ) (n : Fin r → ℕ), (∀ i, 0 < n i) →
      ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
        (A : Fin r → Type u) (_ : ∀ i, DivisionRing (A i)) (_ : ∀ i, Algebra K (A i))
        (_ : ∀ i, Algebra.IsCentral K (A i)) (_ : ∀ i, FiniteDimensional K (A i)),
        (∀ i, deg K (A i) = n i) ∧
        (∀ i, index K (A i) = n i) ∧
        (∀ i, _root_.orderOf (BrauerGroup.mk (CSA.of K (A i))) = n i) ∧
        ∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
          [FiniteDimensional k D] (e : Fin r → ℤ),
          PaperLib.BrauerGroup.index
            (BrauerGroup.baseChange k K (BrauerGroup.mk (CSA.of k D)) *
              ∏ i : Fin r, BrauerGroup.mk (CSA.of K (A i)) ^ e i) =
            deg k D * ∏ i : Fin r, n i / Nat.gcd (n i) (e i).natAbs := by
  intro r
  induction r with
  | zero =>
    intro n _
    refine ⟨k, inferInstance, Algebra.id k, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun D _ _ _ _ _ ↦ ?_⟩
    simp [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
  | succ r ih =>
    intro n hn
    obtain ⟨K₁, instF1, instA1, A₁, instD1, instAA1, instC1, instFin1, hdeg1, _, _,
      hmul1⟩ := ih (fun i : Fin r ↦ n i.castSucc) (fun i ↦ hn i.castSucc)
    let _ := instF1; let _ := instA1
    let _ := instD1; let _ := instAA1; let _ := instC1; let _ := instFin1
    obtain ⟨K₂, instF2, instA2, ε, instDε, instAε, instCε, instFinε, hdegε, _, _,
      hNZD2, hmul2⟩ := exists_cyclicHahnDivisionRing_step K₁ (n (Fin.last r)) (hn (Fin.last r))
    let _ := instF2; let _ := instA2; let _ := instDε; let _ := instAε
    let _ := instCε; let _ := instFinε
    let _ : Algebra k K₂ := _root_.Algebra.compHom K₂ (algebraMap k K₁)
    have _ : IsScalarTower k K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hNZD_A (i : Fin r) : NoZeroDivisors (K₂ ⊗[K₁] A₁ i) := (hNZD2 (A₁ i)).1
    let instDiv1 : ∀ i : Fin r, DivisionRing (K₂ ⊗[K₁] A₁ i) := fun i ↦
      let _ : IsDomain (K₂ ⊗[K₁] A₁ i) := NoZeroDivisors.to_isDomain _
      divisionRingOfFiniteDimensional K₂ (K₂ ⊗[K₁] A₁ i)
    let bLast : DivCSABundle K₂ :=
      { carrier := ε, div := instDε, alg := instAε, cent := instCε, fin := instFinε }
    let bCast (i : Fin r) : DivCSABundle K₂ :=
      let _ := instDiv1 i
      { carrier := K₂ ⊗[K₁] A₁ i, div := instDiv1 i, alg := inferInstance,
        cent := inferInstance, fin := inferInstance }
    let B : Fin (r + 1) → DivCSABundle K₂ := Fin.lastCases bLast bCast
    let A : Fin (r + 1) → Type u := fun j ↦ (B j).carrier
    let instDivA : ∀ j : Fin (r + 1), DivisionRing (A j) := fun j ↦ (B j).div
    let instAlgA : ∀ j : Fin (r + 1), Algebra K₂ (A j) := fun j ↦ (B j).alg
    let instCentA : ∀ j : Fin (r + 1), Algebra.IsCentral K₂ (A j) := fun j ↦ (B j).cent
    let instFinA : ∀ j : Fin (r + 1), FiniteDimensional K₂ (A j) := fun j ↦ (B j).fin
    have hmk_lt (i : Fin r) :
        (let _ := instDivA i.castSucc; let _ := instAlgA i.castSucc
         let _ := instCentA i.castSucc; let _ := instFinA i.castSucc
         BrauerGroup.mk (CSA.of K₂ (A i.castSucc))) =
          BrauerGroup.baseChange K₁ K₂ (BrauerGroup.mk (CSA.of K₁ (A₁ i))) ∧
        (let _ := instDivA i.castSucc; let _ := instAlgA i.castSucc
         let _ := instCentA i.castSucc; let _ := instFinA i.castSucc
         deg K₂ (A i.castSucc)) = n i.castSucc := by
      obtain ⟨hmk, hdeg⟩ := divCSABundle_mk_deg_eq (show B i.castSucc = bCast i by simp [B])
      refine ⟨hmk.trans ?_, hdeg.trans ?_⟩
      · let _ := instDiv1 i
        exact (BrauerGroup.baseChange_mk K₁ K₂ (CSA.of K₁ (A₁ i))).symm
      · let _ := instDiv1 i; dsimp only [bCast]; rw [deg_baseChange, hdeg1 i]
    have hmk_last :
        (let _ := instDivA (Fin.last r); let _ := instAlgA (Fin.last r)
         let _ := instCentA (Fin.last r); let _ := instFinA (Fin.last r)
         BrauerGroup.mk (CSA.of K₂ (A (Fin.last r)))) = BrauerGroup.mk (CSA.of K₂ ε) ∧
        (let _ := instDivA (Fin.last r); let _ := instAlgA (Fin.last r)
         let _ := instCentA (Fin.last r); let _ := instFinA (Fin.last r)
         deg K₂ (A (Fin.last r))) = n (Fin.last r) := by
      obtain ⟨hmk, hdeg⟩ := divCSABundle_mk_deg_eq (show B (Fin.last r) = bLast by simp [B])
      exact ⟨hmk, hdeg.trans hdegε⟩
    have hdegA : ∀ j : Fin (r + 1),
        let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
        deg K₂ (A j) = n j := Fin.lastCases hmk_last.2 (fun i ↦ (hmk_lt i).2)
    have hidxA : ∀ j : Fin (r + 1),
        let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
        index K₂ (A j) = n j := fun j ↦ by
      let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
      exact (@index_eq_deg_of_divisionRing K₂ _ (A j) (instDivA j) (instAlgA j) (instCentA j)
        (instFinA j)).trans (hdegA j)
    have hmulA : ∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
        [FiniteDimensional k D] (e : Fin (r + 1) → ℤ),
        PaperLib.BrauerGroup.index
          (BrauerGroup.baseChange k K₂ (BrauerGroup.mk (CSA.of k D)) *
            ∏ j : Fin (r + 1),
              (let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
               BrauerGroup.mk (CSA.of K₂ (A j))) ^ e j) =
          deg k D * ∏ j : Fin (r + 1), n j / Nat.gcd (n j) (e j).natAbs := by
      intro D _ _ _ _ e
      let x₁ : BrauerGroup.{u, u} K₁ :=
        BrauerGroup.baseChange k K₁ (BrauerGroup.mk (CSA.of k D)) *
          ∏ i : Fin r, BrauerGroup.mk (CSA.of K₁ (A₁ i)) ^ e i.castSucc
      obtain ⟨Δ, instDΔ, instAΔ, instCΔ, instFinΔ, hx₁⟩ :=
        BrauerGroup.exists_eq_mk_centralDivisionRing K₁ x₁
      let _ := instDΔ; let _ := instAΔ; let _ := instCΔ; let _ := instFinΔ
      have hdegΔ : deg K₁ Δ = deg k D * ∏ i : Fin r,
          n i.castSucc / Nat.gcd (n i.castSucc) (e i.castSucc).natAbs := by
        rw [← index_eq_deg_of_divisionRing Δ,
          ← PaperLib.BrauerGroup.index_mk (K := K₁) (CSA.of K₁ Δ), ← hx₁]
        exact hmul1 D (fun i ↦ e i.castSucc)
      have hprod_eq : (∏ i : Fin r,
            (let _ := instDivA i.castSucc; let _ := instAlgA i.castSucc
             let _ := instCentA i.castSucc; let _ := instFinA i.castSucc
             BrauerGroup.mk (CSA.of K₂ (A i.castSucc))) ^ e i.castSucc) =
          BrauerGroup.baseChange K₁ K₂
            (∏ i : Fin r, BrauerGroup.mk (CSA.of K₁ (A₁ i)) ^ e i.castSucc) := by
        rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [(hmk_lt i).1, map_zpow]
      have hlast_eq : (let _ := instDivA (Fin.last r); let _ := instAlgA (Fin.last r)
            let _ := instCentA (Fin.last r); let _ := instFinA (Fin.last r)
            BrauerGroup.mk (CSA.of K₂ (A (Fin.last r)))) = BrauerGroup.mk (CSA.of K₂ ε) :=
        hmk_last.1
      rw [Fin.prod_univ_castSucc (f := fun j : Fin (r + 1) ↦
          (let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
           BrauerGroup.mk (CSA.of K₂ (A j))) ^ e j),
        hprod_eq, hlast_eq, ← BrauerGroup.baseChange_comp k K₁ K₂, MonoidHom.comp_apply,
        ← mul_assoc, ← map_mul,
        show BrauerGroup.baseChange k K₁ (BrauerGroup.mk (CSA.of k D)) *
          ∏ i : Fin r, BrauerGroup.mk (CSA.of K₁ (A₁ i)) ^ e i.castSucc = x₁ from rfl,
        hx₁, hmul2 Δ (e (Fin.last r)), hdegΔ, mul_assoc, Fin.prod_univ_castSucc]
    have hordA : ∀ j : Fin (r + 1),
        let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
        _root_.orderOf (BrauerGroup.mk (CSA.of K₂ (A j))) = n j := fun j ↦ by
      let _ := instDivA j; let _ := instAlgA j; let _ := instCentA j; let _ := instFinA j
      rw [orderOf_eq_iff (hn j)]
      refine ⟨?_, fun d hd0 hdn hpd ↦ ?_⟩
      · rw [← hidxA j, ← PaperLib.BrauerGroup.index_mk (A := CSA.of K₂ (A j))]
        exact BrauerGroup.pow_index_eq_one _
      · let e : Fin (r + 1) → ℤ := fun i ↦ if i = j then (d : ℤ) else 0
        have hp : (∏ i : Fin (r + 1),
            (let _ := instDivA i; let _ := instAlgA i; let _ := instCentA i; let _ := instFinA i
             BrauerGroup.mk (CSA.of K₂ (A i))) ^ e i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by
            dsimp only [e]; split_ifs with h
            · subst h; rw [zpow_natCast]; exact hpd
            · simp
        have hRHS := hmulA k e
        rw [BrauerGroup.mk_base, map_one, one_mul, hp, PaperLib.BrauerGroup.index_one, deg_self,
          one_mul] at hRHS
        have hgt := one_lt_prod_div_gcd hn j (e := e) hd0 hdn (by simp [e])
        omega
    exact ⟨K₂, instF2, inferInstance, A, instDivA, instAlgA, instCentA, instFinA, hdegA, hidxA,
      hordA, hmulA⟩

end PrescribedIndexPeriod

@[expose] public section

/-- Given `r : ℕ` and positive integers `n : Fin r → ℕ`, there exist a field extension `K / k`
and central division `K`-algebras `A : Fin r → Type u` of degrees, Schur indices, and periods
`n i` such that `BrauerGroup.index (∏ i, [A i] ^ e i) = ∏ i, n i / gcd (n i) |e i|` for all
`e : Fin r → ℤ`. -/
theorem exists_centralDivisionRing_tuple_index_sum (k : Type u) [Field k]
    {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (A : Fin r → Type u) (_ : ∀ i, DivisionRing (A i)) (_ : ∀ i, Algebra K (A i))
      (_ : ∀ i, Algebra.IsCentral K (A i)) (_ : ∀ i, FiniteDimensional K (A i)),
      (∀ i, deg K (A i) = n i) ∧
      (∀ i, index K (A i) = n i) ∧
      (∀ i, _root_.orderOf (BrauerGroup.mk (CSA.of K (A i))) = n i) ∧
      ∀ e : Fin r → ℤ,
        PaperLib.BrauerGroup.index (∏ i : Fin r, BrauerGroup.mk (CSA.of K (A i)) ^ e i) =
          ∏ i : Fin r, n i / Nat.gcd (n i) (e i).natAbs := by
  obtain ⟨K, _, _, A, _, _, _, _, hdeg, hidx, hord, hmul⟩ :=
    exists_centralDivisionRing_tuple_index_tensor k r n hn
  refine ⟨K, inferInstance, inferInstance, A, inferInstance, inferInstance, inferInstance,
    inferInstance, hdeg, hidx, hord, fun e ↦ ?_⟩
  simpa [deg_self] using hmul k e

/-- **Prescribed index and period with universal tensor-division stability**: for any base field
`k : Type u` and positive integers `d ∣ n` sharing the same prime factors, there exist a field
extension `K / k` and a finite-dimensional central division `K`-algebra `ε` of Schur index `n` and
period `d` such that `(K ⊗[k] D) ⊗[K] ε` has `NoZeroDivisors` (and hence is a division ring)
for every central division `k`-algebra `D`. -/
theorem exists_centralDivisionRing_index_exp_tensor_divisionRing
    (k : Type u) [Field k] {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hsqf : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ d) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (ε : Type u) (_ : DivisionRing ε)
      (_ : Algebra K ε) (_ : Algebra.IsCentral K ε) (_ : FiniteDimensional K ε),
      index K ε = n ∧ _root_.orderOf (BrauerGroup.mk (CSA.of K ε)) = d ∧
        ∀ (D : Type u) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
          [FiniteDimensional k D],
          NoZeroDivisors ((K ⊗[k] D) ⊗[K] ε) := by
  have hn : 0 < n := by
    by_contra hn0; have hn_eq : n = 0 := by omega
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (d + 1)
    exact absurd (Nat.le_of_dvd hd (hsqf p hp_prime (hn_eq ▸ dvd_zero p))) (by omega)
  let q := n / d
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
  let l : List ℕ := d :: q.primeFactorsList
  let r := l.length
  let m : Fin r → ℕ := fun i ↦ l[i]
  have hm_pos : ∀ i : Fin r, 0 < m i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hd
    · exact (Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)).pos
  have hm_prod : ∏ i : Fin r, m i = n := by
    have hl_prod : ∏ i : Fin r, m i = l.prod := by simp [m, r]
    rw [hl_prod, List.prod_cons, Nat.prod_primeFactorsList hq_pos.ne', Nat.mul_div_cancel' hdn]
  have hm_dvd : ∀ i : Fin r, m i ∣ d := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact dvd_rfl
    · have hp_mem : m j.succ ∈ q.primeFactorsList := List.getElem_mem _
      exact hsqf _ (Nat.prime_of_mem_primeFactorsList hp_mem)
        ((Nat.dvd_of_mem_primeFactorsList hp_mem).trans (Nat.div_dvd_of_dvd hdn))
  obtain ⟨K, _, _, A, _, _, _, _, _, hidxA, _, hmul⟩ :=
    exists_centralDivisionRing_tuple_index_tensor k r m hm_pos
  let x : BrauerGroup.{u, u} K := ∏ i : Fin r, BrauerGroup.mk (CSA.of K (A i))
  obtain ⟨ε, _, _, _, _, hx⟩ := BrauerGroup.exists_eq_mk_centralDivisionRing K x
  have hx_idx : PaperLib.BrauerGroup.index x = n := by
    have h1 := hmul k (fun _ ↦ 1)
    simp only [BrauerGroup.mk_base, map_one, one_mul, zpow_one, deg_self, Int.natAbs_one,
      Nat.gcd_one_right, Nat.div_one, hm_prod] at h1
    exact h1
  have hindex_ε : index K ε = n := by
    rw [← PaperLib.BrauerGroup.index_mk (K := K) (CSA.of K ε), ← hx, hx_idx]
  have hdeg_ε : deg K ε = n := by rw [← index_eq_deg_of_divisionRing ε, hindex_ε]
  have hord_ε : _root_.orderOf (BrauerGroup.mk (CSA.of K ε)) = d := by
    rw [← hx, orderOf_eq_iff hd]
    refine ⟨?_, fun e he0 hed hxe ↦ ?_⟩
    · dsimp only [x]; rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ by
        obtain ⟨t, ht⟩ := hm_dvd i
        rw [ht, pow_mul, ← hidxA i, ← PaperLib.BrauerGroup.index_mk (K := K) (CSA.of K (A i)),
          BrauerGroup.pow_index_eq_one, one_pow]
    · have h1 := hmul k (fun _ ↦ (e : ℤ))
      simp only [BrauerGroup.mk_base, map_one, one_mul, deg_self] at h1
      have hpow_prod : (∏ i : Fin r, BrauerGroup.mk (CSA.of K (A i)) ^ (e : ℤ)) = x ^ e := by
        simp only [zpow_natCast, Finset.prod_pow, x]
      rw [hpow_prod, hxe, PaperLib.BrauerGroup.index_one] at h1
      let i0 : Fin r := ⟨0, by simp [r, l]⟩
      have hgt := one_lt_prod_div_gcd hm_pos i0 (e := fun _ ↦ (e : ℤ)) (d := e) he0 hed
        (Int.natAbs_natCast e)
      omega
  refine ⟨K, inferInstance, inferInstance, ε, inferInstance, inferInstance, inferInstance,
    inferInstance, hindex_ε, hord_ε, fun D _ _ _ _ ↦ ?_⟩
  have hunit : ∀ z : (K ⊗[k] D) ⊗[K] ε, z ≠ 0 → IsUnit z := by
    rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K ((K ⊗[k] D) ⊗[K] ε)]
    have hm1 := hmul D (fun _ ↦ 1)
    simp only [zpow_one, Int.natAbs_one, Nat.gcd_one_right, Nat.div_one, hm_prod] at hm1
    change PaperLib.BrauerGroup.index
        (BrauerGroup.baseChange k K (BrauerGroup.mk (CSA.of k D)) * x) =
      deg k D * n at hm1
    rw [hx, BrauerGroup.baseChange_mk, ← BrauerGroup.mk_tensorProduct,
      PaperLib.BrauerGroup.index_mk] at hm1
    rw [hm1, deg_tensorProduct, deg_baseChange, hdeg_ε]
  exact ⟨fun {a b} hab ↦ by_contra fun hne ↦ by
    push Not at hne; exact hne.2 ((hunit a hne.1).mul_right_eq_zero.mp hab)⟩

/-! ### 2. Unitary diagonal Hermitian involution-index anisotropy bridge -/

section UnitaryHermitianBridge
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar

/-- If a diagonal Hermitian form `v ↦ ∑ i, star (v i) * (h i : D) * v i` over a central algebra
`D / L` with an `L / K`-unitary involution `ι` is anisotropic, then
`PaperLib.Matrix.hermitianDiagStarRing` yields an `L / K`-unitary involution on
`Matrix (Fin k) (Fin k) D` with `involutionIndex L = {0}`. -/
theorem involutionIndex_matrix_hermitianDiag_eq_zero_of_isUnitaryInvolution
    (K L : Type*) [CommSemiring K] [Field L] [Algebra K L] (ι : L ≃ₐ[K] L)
    {k : ℕ} {D : Type*} [Ring D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    [StarRing D] [PaperLib.Algebra.IsUnitaryInvolution K L ι D]
    (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D))
    (haniso : ∀ v : Fin k → D, (∑ i, star (v i) * (h i : D) * v i = 0) → v = 0) :
    let _ : StarRing (Matrix (Fin k) (Fin k) D) := PaperLib.Matrix.hermitianDiagStarRing h hh
    PaperLib.Algebra.involutionIndex L (Matrix (Fin k) (Fin k) D) = {0} ∧
      PaperLib.Algebra.IsUnitaryInvolution K L ι (Matrix (Fin k) (Fin k) D) := by
  intro _
  exact ⟨PaperLib.Algebra.involutionIndex_matrix_hermitianDiag_eq_zero_of_anisotropic
      L h hh haniso,
    PaperLib.Matrix.hermitianDiagIsUnitaryInvolution ι h hh⟩

/-- Division-ring variant of `involutionIndex_matrix_hermitianDiag_eq_zero_of_isUnitaryInvolution`
taking nonzero diagonal coefficients `h : Fin k → D`. -/
theorem involutionIndex_matrix_hermitianDiag_eq_zero_of_hermitianForm
    (K L : Type*) [CommSemiring K] [Field L] [Algebra K L] (ι : L ≃ₐ[K] L)
    {k : ℕ} {D : Type*} [DivisionRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    [StarRing D] [PaperLib.Algebra.IsUnitaryInvolution K L ι D]
    (h : Fin k → D) (h0 : ∀ i, h i ≠ 0) (hh : ∀ i, star (h i) = h i)
    (haniso : ∀ v : Fin k → D, (∑ i, star (v i) * h i * v i = 0) → v = 0) :
    let hu : Fin k → Dˣ := fun i ↦ Units.mk0 (h i) (h0 i)
    let _ : StarRing (Matrix (Fin k) (Fin k) D) := PaperLib.Matrix.hermitianDiagStarRing hu hh
    PaperLib.Algebra.involutionIndex L (Matrix (Fin k) (Fin k) D) = {0} ∧
      PaperLib.Algebra.IsUnitaryInvolution K L ι (Matrix (Fin k) (Fin k) D) :=
  involutionIndex_matrix_hermitianDiag_eq_zero_of_isUnitaryInvolution K L ι
    (fun i ↦ Units.mk0 (h i) (h0 i)) hh haniso

end UnitaryHermitianBridge

/-! ### 3. Active `[Nontrivial]` witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness over `ℚ`: existence of a field extension `K / ℚ` and a
central division `K`-algebra `ε` of Schur index `4` and Brauer period `2` remaining a division
algebra after tensoring with any central division `ℚ`-algebra. -/
theorem exists_centralDivisionRing_index_four_orderOf_two_rat :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (ε : Type) (_ : DivisionRing ε)
      (_ : Algebra K ε) (_ : Algebra.IsCentral K ε) (_ : FiniteDimensional K ε),
      index K ε = 4 ∧ _root_.orderOf (BrauerGroup.mk (CSA.of K ε)) = 2 ∧
        ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
          [FiniteDimensional ℚ D],
          NoZeroDivisors ((K ⊗[ℚ] D) ⊗[K] ε) :=
  exists_centralDivisionRing_index_exp_tensor_divisionRing ℚ (d := 2) (n := 4) Nat.zero_lt_two
    ⟨2, rfl⟩ fun p hp hpn ↦ hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpn)

end Witnesses

end

end TauCeti.Algebra

namespace TauCeti.BrauerGroup

@[expose] public section

/-- Active `[Nontrivial]` witness: a Brauer class of period `1` has Schur index `1`. -/
theorem index_eq_one_of_orderOf_eq_one {K : Type u} [Field K] {x : BrauerGroup.{u, u} K}
    (h : _root_.orderOf x = 1) : PaperLib.BrauerGroup.index x = 1 := by
  rw [orderOf_eq_one_iff.mp h, PaperLib.BrauerGroup.index_one]

end

end TauCeti.BrauerGroup
