module

public import PaperLib.Algebra.Cellular.Dihedral

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Odd Prime-Power Modular Cellularity of Dihedral Group Algebras

Constructive `CellularBasis` and canonical group-inversion cellularity
`CellularAlgebra.IsCellularWith` for finite dihedral group algebras
`MonoidAlgebra K (DihedralGroup (p ^ a))` over fields `K` of odd prime characteristic `p` (`a > 0`),
together with shared cellular-subalgebra closure and generator-adjoin lemmas for modular dihedral
cellularity proofs.

## Main declarations

* `DihedralGroup.cellularMulSubalgebra`,
  `DihedralGroup.mem_cellularMulSubalgebra_of_forall`: subalgebra of elements respecting the
  cellular filtration and left row action at a given cell `μ`.
* `DihedralGroup.adjoin_sr_r_eq_top`: generation of `MonoidAlgebra K (DihedralGroup d)` by
  `sr 0` and `r 1`.
* `DihedralGroup.isCellularWith_of_oddPrimePower`: `IsCellularWith` for
  `MonoidAlgebra K (DihedralGroup (p ^ a))` when `CharP K p`, `p` odd prime, `a > 0`.
-/

public section

open Module Submodule MulOpposite Polynomial TauCeti CellularAlgebra

namespace DihedralGroup

/-- Subalgebra of elements `a : A` preserving the open cellular ideal `span K (b '' {i | i.1 < μ})`
and acting uniformly on row `s` modulo that ideal at cell `μ`. -/
def cellularMulSubalgebra {K A Λ : Type*} {M : Λ → Type*}
    [Field K] [Ring A] [Algebra K A] [Preorder Λ] [∀ μ, Fintype (M μ)]
    (b : Basis (Σ μ : Λ, M μ × M μ) K A) (μ : Λ) : Subalgebra K A where
  carrier := {a : A |
    (∀ y ∈ span K (b '' {i | i.1 < μ}), a * y ∈ span K (b '' {i | i.1 < μ})) ∧
    (∀ s : M μ, ∃ r : M μ → K, ∀ t : M μ,
      a * b ⟨μ, s, t⟩ - ∑ u : M μ, r u • b ⟨μ, u, t⟩ ∈ span K (b '' {i | i.1 < μ}))}
  mul_mem' := by
    rintro a₁ a₂ ⟨hL₁, hS₁⟩ ⟨hL₂, hS₂⟩
    refine ⟨fun y hy ↦ by rw [mul_assoc]; exact hL₁ _ (hL₂ y hy), fun s ↦ ?_⟩
    obtain ⟨r₂, hr₂⟩ := hS₂ s
    choose r₁ hr₁ using hS₁
    refine ⟨fun w ↦ ∑ u : M μ, r₂ u * r₁ u w, fun t ↦ ?_⟩
    have hstep1 : a₁ * (a₂ * b ⟨μ, s, t⟩ - ∑ u : M μ, r₂ u • b ⟨μ, u, t⟩) ∈
        span K (b '' {i | i.1 < μ}) := hL₁ _ (hr₂ t)
    have hstep2 : ∑ u : M μ, r₂ u • (a₁ * b ⟨μ, u, t⟩ - ∑ w : M μ, r₁ u w • b ⟨μ, w, t⟩) ∈
        span K (b '' {i | i.1 < μ}) :=
      sum_mem fun u _ ↦ smul_mem _ _ (hr₁ u t)
    have hid : a₁ * a₂ * b ⟨μ, s, t⟩ - ∑ w : M μ, (∑ u : M μ, r₂ u * r₁ u w) • b ⟨μ, w, t⟩ =
        a₁ * (a₂ * b ⟨μ, s, t⟩ - ∑ u : M μ, r₂ u • b ⟨μ, u, t⟩) +
          ∑ u : M μ, r₂ u • (a₁ * b ⟨μ, u, t⟩ - ∑ w : M μ, r₁ u w • b ⟨μ, w, t⟩) := by
      simp only [mul_sub, smul_sub, Finset.mul_sum, Finset.smul_sum, Finset.sum_sub_distrib,
        mul_smul_comm, smul_smul, mul_assoc]
      have hcomm : (∑ u : M μ, ∑ w : M μ, (r₂ u * r₁ u w) • b ⟨μ, w, t⟩) =
          ∑ w : M μ, (∑ u : M μ, r₂ u * r₁ u w) • b ⟨μ, w, t⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_smul]
      rw [hcomm]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hid]
    exact add_mem hstep1 hstep2
  one_mem' := by
    classical
    exact ⟨fun y hy ↦ by simpa using hy, fun s ↦
      ⟨fun u ↦ if u = s then 1 else 0, fun t ↦ by simp⟩⟩
  add_mem' := by
    rintro a₁ a₂ ⟨hL₁, hS₁⟩ ⟨hL₂, hS₂⟩
    refine ⟨fun y hy ↦ by rw [add_mul]; exact add_mem (hL₁ y hy) (hL₂ y hy), fun s ↦ ?_⟩
    obtain ⟨r₁, hr₁⟩ := hS₁ s
    obtain ⟨r₂, hr₂⟩ := hS₂ s
    refine ⟨fun u ↦ r₁ u + r₂ u, fun t ↦ ?_⟩
    have hid : (a₁ + a₂) * b ⟨μ, s, t⟩ - ∑ u : M μ, (r₁ u + r₂ u) • b ⟨μ, u, t⟩ =
        (a₁ * b ⟨μ, s, t⟩ - ∑ u : M μ, r₁ u • b ⟨μ, u, t⟩) +
          (a₂ * b ⟨μ, s, t⟩ - ∑ u : M μ, r₂ u • b ⟨μ, u, t⟩) := by
      simp_rw [add_mul, add_smul, Finset.sum_add_distrib]; abel
    rw [hid]
    exact add_mem (hr₁ t) (hr₂ t)
  zero_mem' := ⟨fun y _ ↦ by simp, fun s ↦ ⟨0, fun t ↦ by simp⟩⟩
  algebraMap_mem' := fun k ↦ by
    classical
    exact ⟨fun y hy ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact smul_mem _ _ hy,
      fun s ↦ ⟨fun u ↦ if u = s then k else 0, fun t ↦ by
        simp [Algebra.algebraMap_eq_smul_one]⟩⟩

/-- Global cell-action implies membership in `cellularMulSubalgebra b μ` for any `μ`. -/
theorem mem_cellularMulSubalgebra_of_forall {K A Λ : Type*} {M : Λ → Type*}
    [Field K] [Ring A] [Algebra K A] [Preorder Λ] [∀ μ, Fintype (M μ)]
    (b : Basis (Σ μ : Λ, M μ × M μ) K A) {a : A}
    (ha : ∀ (ν : Λ) (s : M ν), ∃ r : M ν → K, ∀ t : M ν,
      a * b ⟨ν, s, t⟩ - ∑ u : M ν, r u • b ⟨ν, u, t⟩ ∈ span K (b '' {i | i.1 < ν}))
    (μ : Λ) : a ∈ cellularMulSubalgebra b μ := by
  refine ⟨fun y hy ↦ ?_, ha μ⟩
  refine span_induction (fun _ hx ↦ ?_) (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
    (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) hy
  rcases hx with ⟨⟨ν, s, t⟩, hlt, rfl⟩
  obtain ⟨r, hr⟩ := ha ν s
  have hdiff : a * b ⟨ν, s, t⟩ - ∑ u : M ν, r u • b ⟨ν, u, t⟩ ∈
      span K (b '' {i | i.1 < μ}) := by
    refine span_mono (Set.image_mono fun ⟨κ, _, _⟩ hκ ↦ lt_trans hκ hlt) (hr t)
  have hsum : ∑ u : M ν, r u • b ⟨ν, u, t⟩ ∈ span K (b '' {i | i.1 < μ}) :=
    sum_mem fun u _ ↦ smul_mem _ _ (subset_span ⟨⟨ν, u, t⟩, hlt, rfl⟩)
  simpa using add_mem hdiff hsum

/-- Extract the row-uniformity witness at `(μ, s)` from `a ∈ cellularMulSubalgebra b μ`. -/
theorem exists_mul_basis_of_mem_cellularMulSubalgebra {K A Λ : Type*} {M : Λ → Type*}
    [Field K] [Ring A] [Algebra K A] [Preorder Λ] [∀ μ, Fintype (M μ)]
    {b : Basis (Σ μ : Λ, M μ × M μ) K A} {μ : Λ} {a : A}
    (ha : a ∈ cellularMulSubalgebra b μ) (s : M μ) :
    ∃ r : M μ → K, ∀ t : M μ,
      a * b ⟨μ, s, t⟩ - ∑ u : M μ, r u • b ⟨μ, u, t⟩ ∈ span K (b '' {i | i.1 < μ}) :=
  ha.2 s

/-- The group algebra `MonoidAlgebra K (DihedralGroup d)` (`d ≥ 1`) is generated as a
`K`-algebra by `sr 0` and `r 1`. -/
theorem adjoin_sr_r_eq_top (K : Type*) [CommRing K] (d : ℕ) [NeZero d] :
    Algebra.adjoin K
      ({MonoidAlgebra.single (sr (0 : ZMod d)) (1 : K),
        MonoidAlgebra.single (r (1 : ZMod d)) (1 : K)} :
          Set (MonoidAlgebra K (DihedralGroup d))) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  refine MonoidAlgebra.induction_linear a (zero_mem _)
    (fun _ _ hx hy ↦ add_mem hx hy) (fun g c ↦ ?_)
  have hr_mem : ∀ k : ZMod d,
      MonoidAlgebra.single (r k) (1 : K) ∈
        Algebra.adjoin K ({MonoidAlgebra.single (sr (0 : ZMod d)) (1 : K),
          MonoidAlgebra.single (r (1 : ZMod d)) (1 : K)} :
            Set (MonoidAlgebra K (DihedralGroup d))) := by
    intro k
    have hpow : MonoidAlgebra.single (r (1 : ZMod d)) (1 : K) ^ k.val =
        MonoidAlgebra.single (r k) 1 := by
      rw [MonoidAlgebra.single_pow, one_pow]
      congr 1
      have hk : ∀ m : ℕ, (r (1 : ZMod d)) ^ m = r (m : ZMod d) := by
        intro m
        induction m with
        | zero => simp [r_zero]
        | succ m ih => rw [pow_succ, ih, r_mul_r, Nat.cast_add, Nat.cast_one]
      rw [hk k.val, ZMod.natCast_zmod_val]
    rw [← hpow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
  have hs_mem : MonoidAlgebra.single (sr (0 : ZMod d)) (1 : K) ∈
      Algebra.adjoin K ({MonoidAlgebra.single (sr (0 : ZMod d)) (1 : K),
        MonoidAlgebra.single (r (1 : ZMod d)) (1 : K)} :
          Set (MonoidAlgebra K (DihedralGroup d))) :=
    Algebra.subset_adjoin (by simp)
  have hsingle : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle]
  refine Subalgebra.smul_mem _ ?_ c
  rcases g with k | k
  · exact hr_mem k
  · have hsr : MonoidAlgebra.single (sr k) (1 : K) =
        MonoidAlgebra.single (sr (0 : ZMod d)) 1 * MonoidAlgebra.single (r k) 1 := by
      rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]
    rw [hsr]
    exact Subalgebra.mul_mem _ hs_mem (hr_mem k)

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private inductive OddDihedralCell (m : ℕ)
  | bot
  | mid (k : Fin m)
  | top
  deriving DecidableEq

private def oddCellRank (m : ℕ) : OddDihedralCell m → ℕ
  | .bot => 0
  | .mid k => m - k.1
  | .top => m + 1

private instance instPreorderOddDihedralCell (m : ℕ) : Preorder (OddDihedralCell m) :=
  Preorder.lift (oddCellRank m)

private abbrev OddDihedralFiber {m : ℕ} : OddDihedralCell m → Type
  | .bot => Unit
  | .mid _ => Fin 2
  | .top => Unit

private instance instFintypeOddDihedralFiber {m : ℕ} (μ : OddDihedralCell m) :
    Fintype (OddDihedralFiber μ) :=
  match μ with
  | .bot => inferInstanceAs (Fintype Unit)
  | .mid _ => inferInstanceAs (Fintype (Fin 2))
  | .top => inferInstanceAs (Fintype Unit)

private def oddDihedralEquiv (m : ℕ) :
    (Σ μ : OddDihedralCell m, OddDihedralFiber μ × OddDihedralFiber μ) ≃
      Bool × Fin (2 * m + 1) where
  toFun
    | ⟨.bot, (), ()⟩ => (false, ⟨2 * m, by omega⟩)
    | ⟨.mid k, 0, 0⟩ => (false, ⟨2 * k.1, by omega⟩)
    | ⟨.mid k, 0, 1⟩ => (false, ⟨2 * k.1 + 1, by omega⟩)
    | ⟨.mid k, 1, 0⟩ => (true, ⟨2 * k.1 + 1, by omega⟩)
    | ⟨.mid k, 1, 1⟩ => (true, ⟨2 * k.1 + 2, by omega⟩)
    | ⟨.top, (), ()⟩ => (true, ⟨0, by omega⟩)
  invFun
    | (false, ⟨i, hi⟩) =>
      if h : i = 2 * m then ⟨.bot, (), ()⟩
      else if hpar : i % 2 = 0 then ⟨.mid ⟨i / 2, by omega⟩, 0, 0⟩
      else ⟨.mid ⟨i / 2, by omega⟩, 0, 1⟩
    | (true, ⟨0, _⟩) => ⟨.top, (), ()⟩
    | (true, ⟨i + 1, hi⟩) =>
      if hpar : i % 2 = 0 then ⟨.mid ⟨i / 2, by omega⟩, 1, 0⟩
      else ⟨.mid ⟨i / 2, by omega⟩, 1, 1⟩
  left_inv x := by
    rcases x with ⟨μ, s, t⟩
    cases μ with
    | bot => cases s; cases t; simp
    | top => cases s; cases t; rfl
    | mid k =>
      fin_cases s <;> fin_cases t <;> dsimp only <;> split_ifs <;>
        simp [Fin.ext_iff] <;> omega
  right_inv p := by
    rcases p with ⟨b, ⟨i, hi⟩⟩
    cases b with
    | false =>
      dsimp only
      split_ifs with h1 h2
      · simp [h1]
      · simp; omega
      · simp; omega
    | true =>
      rcases i with _ | i
      · rfl
      · dsimp only
        split_ifs with h1 <;> simp <;> omega

/-- For any odd prime power `p ^ a` (`a > 0`) and any field `K` of characteristic `p`,
`MonoidAlgebra K (DihedralGroup (p ^ a))` is cellular with respect to group inversion. -/
theorem isCellularWith_of_oddPrimePower {K : Type*} [Field K] (p a : ℕ) [hp : Fact p.Prime]
    [CharP K p] (ha : 0 < a) (hodd : Odd (p ^ a)) :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (p ^ a))) := by
  classical
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (Even.pow_of_ne_zero even_two ha.ne')
    omega
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have hdvd := CharP.cast_eq_zero_iff K p 2 |>.mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let d := p ^ a
  have : NeZero d := ⟨pow_ne_zero a hp.out.ne_zero⟩
  have hd_ge3 : 3 ≤ d := le_trans hp3 (Nat.le_self_pow ha.ne' p)
  rcases hodd with ⟨m, hm⟩
  have hodd : Odd d := ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  let A := MonoidAlgebra K (DihedralGroup d)
  let half : K := (2 : K)⁻¹
  have h2half : (2 : K) * half = 1 := mul_inv_cancel₀ h2
  let s₀ : A := MonoidAlgebra.single (sr (0 : ZMod d)) 1
  let r₁ : A := MonoidAlgebra.single (r (1 : ZMod d)) 1
  let r₁Inv : A := MonoidAlgebra.single (r (-1 : ZMod d)) 1
  let y : A := r₁ - r₁Inv
  let z : A := r₁ + r₁Inv
  let ePlus : A := half • (1 + s₀)
  let eMinus : A := half • (1 - s₀)
  have hs₀_sq : s₀ * s₀ = 1 := by
    dsimp only [s₀]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr₁_inv : r₁ * r₁Inv = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, add_neg_cancel, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr₁Inv_r₁ : r₁Inv * r₁ = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, neg_add_cancel, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr₁_comm : r₁ * r₁Inv = r₁Inv * r₁ := hr₁_inv.trans hr₁Inv_r₁.symm
  have hs₀_r₁ : s₀ * r₁ = r₁Inv * s₀ := by
    dsimp only [s₀, r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, sr_mul_r, r_mul_sr,
      zero_add, sub_neg_eq_add, zero_add]
  have hs₀_r₁Inv : s₀ * r₁Inv = r₁ * s₀ := by
    dsimp only [s₀, r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, sr_mul_r, r_mul_sr,
      zero_add, zero_sub]
  have hs₀_y : s₀ * y = -y * s₀ := by
    simp only [y, mul_sub, sub_mul, hs₀_r₁, hs₀_r₁Inv, neg_sub]
  have hy_s₀ : y * s₀ = -s₀ * y := by
    rw [neg_mul, ← neg_eq_iff_eq_neg.mp (by rw [hs₀_y, neg_mul])]
  have he_plus_idem : ePlus * ePlus = ePlus := by
    have hsq : (1 + s₀) * (1 + s₀) = (2 : K) • (1 + s₀) := by
      simp [add_mul, mul_add, hs₀_sq, two_smul]; abel
    dsimp only [ePlus]
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
    congr 1; linear_combination half * h2half
  have he_minus_idem : eMinus * eMinus = eMinus := by
    have hsq : (1 - s₀) * (1 - s₀) = (2 : K) • (1 - s₀) := by
      simp [sub_mul, mul_sub, hs₀_sq, two_smul]; abel
    dsimp only [eMinus]
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
    congr 1; linear_combination half * h2half
  have he_pm : ePlus * eMinus = 0 := by
    dsimp only [ePlus, eMinus]
    rw [smul_mul_assoc, mul_smul_comm,
      show (1 + s₀) * (1 - s₀) = (0 : A) by simp [add_mul, mul_sub, hs₀_sq]; abel,
      smul_zero, smul_zero]
  have he_mp : eMinus * ePlus = 0 := by
    dsimp only [ePlus, eMinus]
    rw [smul_mul_assoc, mul_smul_comm,
      show (1 - s₀) * (1 + s₀) = (0 : A) by simp [sub_mul, mul_add, hs₀_sq],
      smul_zero, smul_zero]
  have he_sum : ePlus + eMinus = 1 := by
    dsimp only [ePlus, eMinus]
    rw [← smul_add, add_add_sub_cancel, ← two_smul K (1 : A), smul_smul, mul_comm, h2half, one_smul]
  have hy_ePlus : y * ePlus = eMinus * y := by
    dsimp only [ePlus, eMinus]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_add y 1 s₀, sub_mul 1 s₀ y, mul_one y, one_mul y, hy_s₀, neg_mul, sub_eq_add_neg]
  have hy_eMinus : y * eMinus = ePlus * y := by
    dsimp only [ePlus, eMinus]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_sub y 1 s₀, add_mul 1 s₀ y, mul_one y, one_mul y, hy_s₀, neg_mul, sub_neg_eq_add]
  have hs₀_ePlus : s₀ * ePlus = ePlus := by
    dsimp only [ePlus]
    rw [mul_smul_comm, mul_add, mul_one, hs₀_sq, add_comm]
  have hs₀_eMinus : s₀ * eMinus = -eMinus := by
    dsimp only [eMinus]
    rw [mul_smul_comm, mul_sub, mul_one, hs₀_sq, ← smul_neg, neg_sub]
  have he_y_pow : ∀ k : ℕ, y ^ k * ePlus = (if k % 2 = 0 then ePlus else eMinus) * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc]
      by_cases hk : k % 2 = 0
      · have hodd_k : (k + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hk, ite_eq_right hodd_k, hy_ePlus, mul_assoc, ← pow_succ']
      · have heven_k : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_right hk, ite_eq_left heven_k, hy_eMinus, mul_assoc, ← pow_succ']
  have he_y_pow_minus :
      ∀ k : ℕ, y ^ k * eMinus = (if k % 2 = 0 then eMinus else ePlus) * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc]
      by_cases hk : k % 2 = 0
      · have hodd_k : (k + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hk, ite_eq_right hodd_k, hy_eMinus, mul_assoc, ← pow_succ']
      · have heven_k : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_right hk, ite_eq_left heven_k, hy_ePlus, mul_assoc, ← pow_succ']
  have he_inv_plus : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) ePlus).unop =
    ePlus := by
    have hs_inv : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) s₀).unop = s₀ := by
      dsimp only [s₀]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
    dsimp only [ePlus]
    rw [map_smul, MulOpposite.unop_smul, map_add, MulOpposite.unop_add, map_one,
      MulOpposite.unop_one, hs_inv]
  have he_inv_minus : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) eMinus).unop =
    eMinus := by
    have hs_inv : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) s₀).unop = s₀ := by
      dsimp only [s₀]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
    dsimp only [eMinus]
    rw [map_smul, MulOpposite.unop_smul, map_sub, MulOpposite.unop_sub, map_one,
      MulOpposite.unop_one, hs_inv]
  have hy_inv : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) y).unop = -y := by
    have hr₁_inv_op : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) r₁).unop = r₁Inv := by
      dsimp only [r₁, r₁Inv]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r]
    have hr₁Inv_inv_op : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) r₁Inv).unop =
      r₁ := by
      dsimp only [r₁, r₁Inv]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r, neg_neg]
    dsimp only [y]
    rw [map_sub, MulOpposite.unop_sub, hr₁_inv_op, hr₁Inv_inv_op, neg_sub]
  let r₂ : A := MonoidAlgebra.single (r (2 : ZMod d)) 1
  let w : A := r₂ - 1
  have hr₂_pow_d : r₂ ^ d = 1 := by
    dsimp only [r₂]
    rw [MonoidAlgebra.single_pow, one_pow]
    have h2d : (r (2 : ZMod d)) ^ d = 1 := by
      have hmul : ∀ t : ℕ, (r (2 : ZMod d)) ^ t = r ((t * 2 : ℕ) : ZMod d) := by
        intro t
        induction t with
        | zero => simp [r_zero]
        | succ t ih => rw [pow_succ, ih, r_mul_r]; congr 1; push_cast; ring
      rw [hmul d]
      simp [r_zero]
    rw [h2d, MonoidAlgebra.one_def]
  have hw_comm : r₁Inv * w = w * r₁Inv := by
    dsimp only [w, r₂, r₁Inv]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      r_mul_r, r_mul_r, add_comm (-1 : ZMod d) 2]
  have hy_eq_w : y = r₁Inv * w := by
    dsimp only [y, w, r₁, r₁Inv, r₂]
    rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, r_mul_r, mul_one]
    congr 1; ring_nf
  have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
    have : CharP K[X] p := Polynomial.charP
    simpa using (sub_pow_char_pow (R := K[X]) (p := p) (n := a) (x := 1) (y := X))
  have hw_pow_d : w ^ d = 0 := by
    have hev_d := congrArg (Polynomial.aeval r₂) hXpow
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, hr₂_pow_d, sub_self] at hev_d
    rw [show w = -(1 - r₂) from by simp [w], neg_pow, hev_d, mul_zero]
  have hy_pow_d : y ^ d = 0 := by
    rw [hy_eq_w, Commute.mul_pow hw_comm, hw_pow_d, mul_zero]
  have hyd1 : y ^ (d - 1) ≠ 0 := by
    have hpoly : (1 - X : K[X]) ^ (d - 1) = ∑ j ∈ Finset.range d, X ^ j := by
      have hne : (1 - X : K[X]) ≠ 0 := by
        intro h0
        have h1 := congrArg (·.eval 0) h0
        simp at h1
      refine mul_left_cancel₀ hne ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hXpow, ← geom_sum_mul_neg X d, mul_comm]
    have hev := congrArg (Polynomial.aeval r₂) hpoly
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, map_sum] at hev
    rw [← Fin.sum_univ_eq_sum_range] at hev
    have hr₂_pow (j : Fin d) : r₂ ^ j.1 = MonoidAlgebra.single (r ((2 * j.1 : ℕ) : ZMod d)) 1 := by
      dsimp only [r₂]
      rw [MonoidAlgebra.single_pow, one_pow]
      congr 1
      induction j.1 with
      | zero => simp [r_zero]
      | succ k ih => rw [pow_succ, ih, r_mul_r]; congr 1; push_cast; ring
    have hnegw : (1 - r₂) ^ (d - 1) = ∑ k : ZMod d, MonoidAlgebra.single (r k) (1 : K) := by
      rw [hev]
      simp_rw [hr₂_pow]
      have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
      let e2 : Fin d ≃ ZMod d :=
        { toFun := fun j ↦ (2 * j.1 : ℕ)
          invFun := fun k ↦ ⟨((ZMod.unitOfCoprime 2 hcop)⁻¹ * k).val, ZMod.val_lt _⟩
          left_inv := fun j ↦ by
            ext
            dsimp only
            have hz : ((ZMod.unitOfCoprime 2 hcop : ZMod d)⁻¹ * ((2 * j.1 : ℕ) : ZMod d)) =
                (j.1 : ZMod d) := by
              push_cast
              rw [← mul_assoc, mul_comm _ (2 : ZMod d)]
              change ((ZMod.unitOfCoprime 2 hcop : ZMod d) *
                ((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod d)ˣ)) * (j.1 : ZMod d) = _
              rw [Units.mul_inv, one_mul]
            exact (congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt j.2)
          right_inv := fun k ↦ by
            dsimp only
            push_cast
            rw [ZMod.natCast_zmod_val, ← mul_assoc]
            change ((ZMod.unitOfCoprime 2 hcop : ZMod d) *
              ((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod d)ˣ)) * k = k
            rw [Units.mul_inv, one_mul] }
      exact Fintype.sum_equiv e2 _ _ fun _ ↦ rfl
    have hsum_nz : (1 - r₂) ^ (d - 1) ≠ 0 := by
      intro h0
      have hcoeff_sum : ∀ (s : Finset (ZMod d)) (f : ZMod d → A),
          (∑ k ∈ s, f k).coeff (r (0 : ZMod d)) = ∑ k ∈ s, (f k).coeff (r (0 : ZMod d)) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih]
      have hcoeff := congrArg (fun u : A ↦ u.coeff (r (0 : ZMod d))) h0
      rw [hnegw, hcoeff_sum, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      have h1 : ∀ k : ZMod d,
          (MonoidAlgebra.single (r k) (1 : K)).coeff (r (0 : ZMod d)) =
            if k = 0 then 1 else 0 := fun k ↦ by
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hk : k = 0
        · subst hk; simp
        · have hne : r k ≠ r (0 : ZMod d) := fun h ↦ hk (r.inj h)
          rw [ite_eq_right hne, ite_eq_right hk]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcoeff
      exact one_ne_zero hcoeff
    have hyw : y ^ (d - 1) = ((-1 : K) ^ (d - 1)) • (r₁Inv ^ (d - 1) * (1 - r₂) ^ (d - 1)) := by
      rw [hy_eq_w, Commute.mul_pow hw_comm, show w = -(1 - r₂) from by simp [w]]
      rw [neg_pow, show (-1 : A) = (-1 : K) • (1 : A) by simp, smul_pow, one_pow,
        smul_mul_assoc, one_mul, mul_smul_comm]
    rw [hyw]
    intro h0
    have h1 : r₁Inv ^ (d - 1) * (1 - r₂) ^ (d - 1) = 0 := by
      have hu : ((-1 : K) ^ (d - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact smul_eq_zero.mp h0 |>.resolve_left hu
    have hunit : IsUnit (r₁Inv ^ (d - 1)) := by
      refine ⟨⟨r₁Inv ^ (d - 1), r₁ ^ (d - 1), ?_, ?_⟩, rfl⟩
      · rw [← Commute.mul_pow hr₁_comm.symm, hr₁Inv_r₁, one_pow]
      · rw [← Commute.mul_pow hr₁_comm, hr₁_inv, one_pow]
    exact hsum_nz (hunit.mul_right_eq_zero.mp h1)
  have hy_linInd : LinearIndependent K (fun i : Fin d ↦ y ^ i.1) := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra! hex
    have hne : (s.filter fun i ↦ c i ≠ 0).Nonempty := by
      obtain ⟨i, hi, hci⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := (s.filter fun i ↦ c i ≠ 0).exists_minimal hne
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hlt_zero : ∀ j ∈ s, j < i₀ → c j = 0 := by
      intro j hj hlt
      by_contra hcj
      exact hlt.not_ge (@hi₀_min j (Finset.mem_filter.mpr ⟨hj, hcj⟩) hlt.le)
    have hmul : y ^ (d - 1 - i₀.1) * ∑ i ∈ s, c i • y ^ i.1 = c i₀ • y ^ (d - 1) := by
      rw [Finset.mul_sum, Finset.sum_eq_single i₀]
      · rw [mul_smul_comm, ← pow_add]; congr 2; omega
      · intro j hj hne_j
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · rw [hlt_zero j hj hlt, zero_smul, mul_zero]
        · rw [mul_smul_comm, ← pow_add]
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show d ≤ (d - 1 - i₀.1) + j.1 by omega)
          rw [hk, pow_add, hy_pow_d, zero_mul, smul_zero]
      · intro hni₀; exact False.elim (hni₀ (Finset.mem_filter.mp hi₀_mem).1)
    rw [hsum, mul_zero] at hmul
    exact hci₀ (smul_eq_zero_iff_left hyd1 |>.mp hmul.symm)
  let rSpan : Submodule K A :=
    span K (Set.range fun j : ZMod d ↦ MonoidAlgebra.single (r j) (1 : K))
  have hrSpan_mul : ∀ a ∈ rSpan, ∀ b ∈ rSpan, a * b ∈ rSpan := by
    intro a ha b hb
    refine span_induction (fun _ hax ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact smul_mem _ _ h1) ha
    rcases hax with ⟨ja, rfl⟩
    refine span_induction (fun _ hbx ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) hb
    rcases hbx with ⟨jb, rfl⟩
    rw [MonoidAlgebra.single_mul_single, r_mul_r, one_mul]
    exact subset_span ⟨ja + jb, rfl⟩
  have hy_mem_rSpan : y ∈ rSpan :=
    sub_mem (subset_span ⟨1, rfl⟩) (subset_span ⟨-1, rfl⟩)
  have hz_mem_rSpan : z ∈ rSpan :=
    add_mem (subset_span ⟨1, rfl⟩) (subset_span ⟨-1, rfl⟩)
  have hone_mem_rSpan : (1 : A) ∈ rSpan := by
    rw [MonoidAlgebra.one_def, ← r_zero]; exact subset_span ⟨0, rfl⟩
  have hy_pow_mem_rSpan : ∀ k : ℕ, y ^ k ∈ rSpan := by
    intro k
    induction k with
    | zero => simpa using hone_mem_rSpan
    | succ k ih => rw [pow_succ]; exact hrSpan_mul _ ih _ hy_mem_rSpan
  have hrSpan_coeff_sr : ∀ u ∈ rSpan, ∀ k : ZMod d, u.coeff (sr k) = 0 := by
    intro u hu
    refine span_induction (fun _ hx k ↦ ?_) (fun k ↦ by simp)
      (fun a₁ a₂ _ _ h1 h2 k ↦ by
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
      (fun c a₁ _ h1 k ↦ by
        rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hu
    rcases hx with ⟨j, rfl⟩
    simp [MonoidAlgebra.coeff_single]
  have hs₀_rSpan_coeff_r : ∀ u ∈ rSpan, ∀ k : ZMod d, (s₀ * u).coeff (r k) = 0 := by
    intro u hu
    refine span_induction (fun _ hx k ↦ ?_) (fun k ↦ by simp)
      (fun a₁ a₂ _ _ h1 h2 k ↦ by
        rw [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
      (fun c a₁ _ h1 k ↦ by
        rw [mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hu
    rcases hx with ⟨j, rfl⟩
    dsimp only [s₀]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, one_mul]
    simp [MonoidAlgebra.coeff_single]
  have hkill_ePlus_rSpan : ∀ u ∈ rSpan, ePlus * u = 0 → u = 0 := by
    intro u hu heu
    have hsum0 : u + s₀ * u = 0 := by
      dsimp only [ePlus] at heu
      rw [smul_mul_assoc, add_mul, one_mul] at heu
      exact smul_eq_zero.mp heu |>.resolve_left (inv_ne_zero h2)
    refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
    rcases g with k | k
    · have h0 := congrArg (·.coeff (r k)) hsum0
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hs₀_rSpan_coeff_r u hu k, add_zero] at h0
      exact h0
    · exact hrSpan_coeff_sr u hu k
  have hkill_eMinus_rSpan : ∀ u ∈ rSpan, eMinus * u = 0 → u = 0 := by
    intro u hu heu
    have hsum0 : u - s₀ * u = 0 := by
      dsimp only [eMinus] at heu
      rw [smul_mul_assoc, sub_mul, one_mul] at heu
      exact smul_eq_zero.mp heu |>.resolve_left (inv_ne_zero h2)
    refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
    rcases g with k | k
    · have h0 := congrArg (·.coeff (r k)) hsum0
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hs₀_rSpan_coeff_r u hu k, sub_zero] at h0
      exact h0
    · exact hrSpan_coeff_sr u hu k
  let bBoolFun : Bool × Fin d → A := fun p ↦ cond p.1 (eMinus * y ^ p.2.1) (ePlus * y ^ p.2.1)
  have hbBool_linInd : LinearIndependent K bBoolFun := by
    rw [linearIndependent_iff']
    intro s c hsum
    have hsum_split :
        (∑ p ∈ s.filter (fun p ↦ p.1 = false), c p • (ePlus * y ^ p.2.1)) +
        (∑ p ∈ s.filter (fun p ↦ p.1 = true), c p • (eMinus * y ^ p.2.1)) = 0 := by
      have hpart := Finset.sum_filter_add_sum_filter_not s (fun p : Bool × Fin d ↦ p.1 = false)
        (fun p ↦ c p • bBoolFun p)
      rw [hsum] at hpart
      rw [← hpart]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpf : p.1 = false := (Finset.mem_filter.mp hp).2
        simp [bBoolFun, hpf]
      · refine Finset.sum_congr (by ext p; simp) fun p hp ↦ ?_
        have hpt : p.1 = true := Bool.eq_true_of_ne_false (Finset.mem_filter.mp hp).2
        simp [bBoolFun, hpt]
    have hc_bool (b0 : Bool) (p : Bool × Fin d) (hp : p ∈ s) (hb : p.1 = b0) : c p = 0 := by
      let eB := cond b0 eMinus ePlus
      have he_b_idem : eB * eB = eB := by cases b0 <;> simp [eB, he_plus_idem, he_minus_idem]
      have he_b_orth : eB * cond (!b0) eMinus ePlus = 0 := by
        cases b0 <;> simp [eB, he_pm, he_mp]
      have hkill : ∀ u ∈ rSpan, eB * u = 0 → u = 0 := by
        cases b0
        · exact hkill_ePlus_rSpan
        · exact hkill_eMinus_rSpan
      have hsum_b :
          (∑ q ∈ s.filter (fun q ↦ q.1 = b0), c q • (eB * y ^ q.2.1)) +
          (∑ q ∈ s.filter (fun q ↦ q.1 = !b0),
            c q • (cond (!b0) eMinus ePlus * y ^ q.2.1)) = 0 := by
        cases b0
        · exact hsum_split
        · dsimp only [eB, Bool.not_true, Bool.cond_false, Bool.cond_true]
          rw [add_comm]
          exact hsum_split
      have hmulB : eB * ((∑ q ∈ s.filter (fun q ↦ q.1 = b0), c q • (eB * y ^ q.2.1)) +
          (∑ q ∈ s.filter (fun q ↦ q.1 = !b0),
            c q • (cond (!b0) eMinus ePlus * y ^ q.2.1))) = 0 := by
        rw [hsum_b, mul_zero]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmulB
      simp_rw [mul_smul_comm, ← mul_assoc, he_b_idem, he_b_orth, zero_mul, smul_zero,
        Finset.sum_const_zero, add_zero] at hmulB
      have hfac : eB * (∑ q ∈ s.filter (fun q ↦ q.1 = b0), c q • y ^ q.2.1) = 0 := by
        rw [Finset.mul_sum]
        simpa [mul_smul_comm] using hmulB
      have hmem_span : (∑ q ∈ s.filter (fun q ↦ q.1 = b0), c q • y ^ q.2.1) ∈ rSpan :=
        sum_mem fun q _ ↦ smul_mem _ _ (hy_pow_mem_rSpan q.2.1)
      have hu0 := hkill _ hmem_span hfac
      let c' : Fin d → K := fun i ↦ if (b0, i) ∈ s then c (b0, i) else 0
      have hsum_fin : ∑ i : Fin d, c' i • y ^ i.1 = 0 := by
        have hsub : (∑ q ∈ s.filter (fun q ↦ q.1 = b0), c q • y ^ q.2.1) =
            ∑ i ∈ (s.filter (fun q ↦ q.1 = b0)).image Prod.snd, c (b0, i) • y ^ i.1 := by
          refine Finset.sum_nbij' Prod.snd (fun i ↦ (b0, i)) ?_ ?_ ?_ ?_ ?_
          · intro q hq; exact Finset.mem_image_of_mem _ hq
          · intro i hi
            obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hi
            have hb' : b = b0 := (Finset.mem_filter.mp hbj).2
            simpa [hb'] using hbj
          · intro ⟨b, j⟩ hq
            have hb' : b = b0 := (Finset.mem_filter.mp hq).2
            rw [hb']
          · intro i _; rfl
          · intro ⟨b, j⟩ hq
            have hb' : b = b0 := (Finset.mem_filter.mp hq).2
            rw [hb']
        rw [hsub] at hu0
        rw [← hu0, ← Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          have hnot : (b0, i) ∉ s := fun hmem ↦ by
            have hfil : (b0, i) ∈ s.filter (fun q : Bool × Fin d ↦ q.1 = b0) :=
              Finset.mem_filter.mpr ⟨hmem, rfl⟩
            exact hi (Finset.mem_image_of_mem Prod.snd hfil)
          simp [c', hnot]]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hi
        have hb' : b = b0 := (Finset.mem_filter.mp hbj).2
        have hmem : (b0, j) ∈ s := by rw [← hb']; exact (Finset.mem_filter.mp hbj).1
        simp [c', hmem]
      have hlin := (linearIndependent_iff'.mp hy_linInd) Finset.univ c' hsum_fin
      rcases p with ⟨b, i⟩
      dsimp only at hb
      rw [hb] at hp
      have h0 := hlin i (Finset.mem_univ i)
      simpa [c', hp, hb] using h0
    intro p hp
    exact hc_bool p.1 p hp rfl
  have hfinrank_A : Module.finrank K A = Fintype.card (Bool × Fin d) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (DihedralGroup d) K),
      DihedralGroup.card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  let bBool : Basis (Bool × Fin d) K A :=
    basisOfLinearIndependentOfCardEqFinrank' bBoolFun hbBool_linInd hfinrank_A.symm
  have hd_eq : 2 * m + 1 = d := by omega
  let eOdd : (Σ μ : OddDihedralCell m, OddDihedralFiber μ × OddDihedralFiber μ) ≃
      Bool × Fin d :=
    (oddDihedralEquiv m).trans (Equiv.prodCongr (Equiv.refl Bool) (Fin.castOrderIso hd_eq).toEquiv)
  let sgn : (Σ μ : OddDihedralCell m, OddDihedralFiber μ × OddDihedralFiber μ) → Kˣ :=
    fun ⟨μ, s, _⟩ ↦ match μ with
      | .mid _ => if s = 1 then (-1 : Kˣ) else 1
      | _ => 1
  let bCell : Basis (Σ μ : OddDihedralCell m, OddDihedralFiber μ × OddDihedralFiber μ) K A :=
    (bBool.reindex eOdd.symm).unitsSMul sgn
  have hb_apply (idx : Σ μ : OddDihedralCell m, OddDihedralFiber μ × OddDihedralFiber μ) :
      bCell idx = (sgn idx : K) • bBoolFun (eOdd idx) := by
    simp [bCell, bBool, Basis.unitsSMul_apply, Basis.reindex_apply, Units.smul_def]
  have hb_bot : bCell ⟨.bot, (), ()⟩ = ePlus * y ^ (2 * m) := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hb_top : bCell ⟨.top, (), ()⟩ = eMinus := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hb_mid00 (k : Fin m) : bCell ⟨.mid k, 0, 0⟩ = ePlus * y ^ (2 * k.1) := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hb_mid01 (k : Fin m) : bCell ⟨.mid k, 0, 1⟩ = ePlus * y ^ (2 * k.1 + 1) := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hb_mid10 (k : Fin m) : bCell ⟨.mid k, 1, 0⟩ = -(eMinus * y ^ (2 * k.1 + 1)) := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hb_mid11 (k : Fin m) : bCell ⟨.mid k, 1, 1⟩ = -(eMinus * y ^ (2 * k.1 + 2)) := by
    rw [hb_apply]; simp [sgn, eOdd, oddDihedralEquiv, bBoolFun]
  have hz_exp : ∃ c : Fin d → K, z = ∑ i : Fin d, c i • y ^ i.1 := by
    have hfinrank_rSpan : Module.finrank K rSpan = Fintype.card (Fin d) := by
      let bR : ZMod d → rSpan := fun j ↦ ⟨MonoidAlgebra.single (r j) 1, subset_span ⟨j, rfl⟩⟩
      have hbR_lin : LinearIndependent K bR := by
        rw [linearIndependent_iff']
        intro s c hc
        have hsum0 : ∑ j ∈ s, c j • MonoidAlgebra.single (r j) (1 : K) = 0 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
            using congrArg Subtype.val hc
        intro j hj
        have hcoeff := congrArg (·.coeff (r j)) hsum0
        simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply, hj] using hcoeff
      have hbR_span : ⊤ ≤ span K (Set.range bR) := by
        intro ⟨u, hu⟩ _
        refine span_induction (fun _ hx ↦ ?_) (zero_mem _)
          (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
          (fun a _ _ h1 ↦ smul_mem _ _ h1) hu
        rcases hx with ⟨j, rfl⟩
        exact subset_span ⟨j, rfl⟩
      have hcard_r : Module.finrank K rSpan = Fintype.card (ZMod d) :=
        Module.finrank_eq_card_basis (Basis.mk hbR_lin hbR_span)
      rw [hcard_r, ZMod.card, Fintype.card_fin]
    let yR : Fin d → rSpan := fun i ↦ ⟨y ^ i.1, hy_pow_mem_rSpan i.1⟩
    have hyR_lin : LinearIndependent K yR := by
      rw [linearIndependent_iff']
      intro s c hc
      have hsum0 : ∑ i ∈ s, c i • y ^ i.1 = 0 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
          using congrArg Subtype.val hc
      exact (linearIndependent_iff'.mp hy_linInd) s c hsum0
    let bY : Basis (Fin d) K rSpan :=
      basisOfLinearIndependentOfCardEqFinrank' yR hyR_lin hfinrank_rSpan.symm
    let c : Fin d → K := fun i ↦ bY.repr ⟨z, hz_mem_rSpan⟩ i
    refine ⟨c, ?_⟩
    have h1 := congrArg Subtype.val (bY.sum_repr ⟨z, hz_mem_rSpan⟩).symm
    simpa [bY, yR, c] using h1
  obtain ⟨cz, hcz_exp⟩ := hz_exp
  let bCellCB : CellularBasis K A OddDihedralFiber :=
    { basis := bCell
      antiInvolution := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d)
      unop_antiInvolution_basis := fun μ s t ↦ by
        have hy_pow_inv (j : ℕ)
          : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) (y ^ j)).unop =
            ((-1 : K) ^ j) • y ^ j := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ', map_mul, MulOpposite.unop_mul, ih, hy_inv, smul_mul_assoc, mul_neg,
              smul_neg, pow_succ (-1 : K) j, mul_neg_one, neg_smul]
            congr 2
            exact Commute.pow_self y j
        cases μ with
        | bot =>
          cases s; cases t
          rw [hb_bot, map_mul, MulOpposite.unop_mul, hy_pow_inv (2 * m), he_inv_plus,
            smul_mul_assoc, show (-1 : K) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow],
            one_smul, he_y_pow (2 * m), ite_eq_left (by omega)]
        | top =>
          cases s; cases t
          rw [hb_top, he_inv_minus]
        | mid k =>
          rcases fin2_eq_zero_or_one s with rfl | rfl <;>
            rcases fin2_eq_zero_or_one t with rfl | rfl
          · rw [hb_mid00, map_mul, MulOpposite.unop_mul, hy_pow_inv (2 * k.1), he_inv_plus,
              smul_mul_assoc, show (-1 : K) ^ (2 * k.1) = 1 by rw [pow_mul, neg_one_sq, one_pow],
              one_smul, he_y_pow (2 * k.1), ite_eq_left (by omega)]
          · rw [hb_mid01, hb_mid10, map_mul, MulOpposite.unop_mul, hy_pow_inv (2 * k.1 + 1),
              he_inv_plus, smul_mul_assoc,
              show (-1 : K) ^ (2 * k.1 + 1) = -1 by
                rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring,
              neg_one_smul, he_y_pow (2 * k.1 + 1), ite_eq_right (by omega)]
          · rw [hb_mid10, hb_mid01, map_neg, MulOpposite.unop_neg, map_mul, MulOpposite.unop_mul,
              hy_pow_inv (2 * k.1 + 1), he_inv_minus, smul_mul_assoc,
              show (-1 : K) ^ (2 * k.1 + 1) = -1 by
                rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring,
              neg_one_smul, neg_neg, he_y_pow_minus (2 * k.1 + 1), ite_eq_right (by omega)]
          · rw [hb_mid11, map_neg, MulOpposite.unop_neg, map_mul, MulOpposite.unop_mul,
              hy_pow_inv (2 * k.1 + 2), he_inv_minus, smul_mul_assoc,
              show (-1 : K) ^ (2 * k.1 + 2) = 1 by
                rw [show 2 * k.1 + 2 = 2 * (k.1 + 1) by omega, pow_mul, neg_one_sq, one_pow],
              one_smul, he_y_pow_minus (2 * k.1 + 2), ite_eq_left (by omega)]
      exists_mul_basis := fun a μ s ↦ by
        have htop_adjoin : Algebra.adjoin K ({s₀, r₁} : Set A) = ⊤ :=
          adjoin_sr_r_eq_top K d
        have ha_mem : a ∈ cellularMulSubalgebra bCell μ := by
          have ha_top : a ∈ (⊤ : Subalgebra K A) := trivial
          rw [← htop_adjoin] at ha_top
          refine Algebra.adjoin_le ?_ ha_top
          have hy_mul_ePlus (j : ℕ) : y * (ePlus * y ^ j) =
              if j + 1 < d then eMinus * y ^ (j + 1) else 0 := by
            rw [← mul_assoc, hy_ePlus, mul_assoc, ← pow_succ']
            split_ifs with hj
            · rfl
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
              rw [ht, pow_add, hy_pow_d, zero_mul, mul_zero]
          have hy_mul_eMinus (j : ℕ) : y * (eMinus * y ^ j) =
              if j + 1 < d then ePlus * y ^ (j + 1) else 0 := by
            rw [← mul_assoc, hy_eMinus, mul_assoc, ← pow_succ']
            split_ifs with hj
            · rfl
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
              rw [ht, pow_add, hy_pow_d, zero_mul, mul_zero]
          let L : Submodule K A := span K (bCell '' {i | i.1 < μ})
          have hePlus_mem_L : ∀ ν : OddDihedralCell m, ν < μ → ∀ u v, bCell ⟨ν, u, v⟩ ∈ L :=
            fun ν hlt u v ↦ subset_span ⟨⟨ν, u, v⟩, hlt, rfl⟩
          have hePlus_ge_of (k0 : ℕ) (hlt_bot : (OddDihedralCell.bot : OddDihedralCell m) < μ)
              (hk0_lt : ∀ j, 2 * k0 + 2 ≤ j → ∀ hj2m : j < 2 * m,
                OddDihedralCell.mid ⟨j / 2, by omega⟩ < μ) :
              ∀ j, 2 * k0 + 2 ≤ j → ePlus * y ^ j ∈ L := by
            intro j hj
            by_cases hjd : d ≤ j
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjd
              rw [ht, pow_add, hy_pow_d, zero_mul, mul_zero]; exact zero_mem _
            · have hjlt : j < 2 * m + 1 := by omega
              by_cases hjm : j = 2 * m
              · rw [hjm, ← hb_bot]; exact hePlus_mem_L .bot hlt_bot () ()
              · have hj_lt_2m : j < 2 * m := by omega
                have hmid_lt := hk0_lt j hj hj_lt_2m
                rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
                · rw [show j = 2 * (j / 2) by omega, ← hb_mid00 ⟨j / 2, by omega⟩]
                  exact hePlus_mem_L (.mid ⟨j / 2, by omega⟩) hmid_lt 0 0
                · rw [show j = 2 * (j / 2) + 1 by omega, ← hb_mid01 ⟨j / 2, by omega⟩]
                  exact hePlus_mem_L (.mid ⟨j / 2, by omega⟩) hmid_lt 0 1
          have hs₀_in : s₀ ∈ cellularMulSubalgebra bCell μ := by
            refine ⟨fun x hx ↦ ?_, fun s' ↦ ?_⟩
            · refine span_induction (fun _ hx' ↦ ?_) (by simp)
                (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
                (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) hx
              rcases hx' with ⟨⟨ν, u, v⟩, hlt, rfl⟩
              cases ν with
              | bot =>
                cases u; cases v
                rw [hb_bot, ← mul_assoc, hs₀_ePlus, ← hb_bot]; exact hePlus_mem_L .bot hlt () ()
              | top =>
                cases u; cases v
                rw [hb_top, hs₀_eMinus, ← hb_top]; exact neg_mem (hePlus_mem_L .top hlt () ())
              | mid k' =>
                rcases fin2_eq_zero_or_one u with rfl | rfl <;>
                  rcases fin2_eq_zero_or_one v with rfl | rfl
                · rw [hb_mid00, ← mul_assoc, hs₀_ePlus, ← hb_mid00]
                  exact hePlus_mem_L (.mid k') hlt 0 0
                · rw [hb_mid01, ← mul_assoc, hs₀_ePlus, ← hb_mid01]
                  exact hePlus_mem_L (.mid k') hlt 0 1
                · rw [hb_mid10, mul_neg, ← mul_assoc, hs₀_eMinus, neg_mul, neg_neg,
                    ← neg_neg (eMinus * y ^ (2 * k'.1 + 1)), ← hb_mid10]
                  exact neg_mem (hePlus_mem_L (.mid k') hlt 1 0)
                · rw [hb_mid11, mul_neg, ← mul_assoc, hs₀_eMinus, neg_mul, neg_neg,
                    ← neg_neg (eMinus * y ^ (2 * k'.1 + 2)), ← hb_mid11]
                  exact neg_mem (hePlus_mem_L (.mid k') hlt 1 1)
            · cases μ with
              | bot =>
                cases s'
                refine ⟨fun _ ↦ 1, fun t ↦ ?_⟩
                cases t; rw [Finset.univ_unique, Finset.sum_singleton, hb_bot, ← mul_assoc,
                  hs₀_ePlus, one_smul, sub_self]; exact zero_mem _
              | top =>
                cases s'
                refine ⟨fun _ ↦ -1, fun t ↦ ?_⟩
                cases t; rw [Finset.univ_unique, Finset.sum_singleton, hb_top, hs₀_eMinus,
                  neg_one_smul, sub_self]; exact zero_mem _
              | mid k =>
                rcases fin2_eq_zero_or_one s' with rfl | rfl
                · refine ⟨fun u ↦ if u = 0 then 1 else 0, fun t ↦ ?_⟩
                  rcases fin2_eq_zero_or_one t with rfl | rfl
                  · simp [hb_mid00, ← mul_assoc, hs₀_ePlus]
                  · simp [hb_mid01, ← mul_assoc, hs₀_ePlus]
                · refine ⟨fun u ↦ if u = 1 then -1 else 0, fun t ↦ ?_⟩
                  rcases fin2_eq_zero_or_one t with rfl | rfl
                  · simp [hb_mid10, mul_neg, ← mul_assoc, hs₀_eMinus]
                  · simp [hb_mid11, mul_neg, ← mul_assoc, hs₀_eMinus]
          have hy_pres_L : ∀ x ∈ L, y * x ∈ L := by
            intro x hx
            refine span_induction (fun _ hx' ↦ ?_) (by simp)
              (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
              (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) hx
            rcases hx' with ⟨⟨ν, u, v⟩, hlt, rfl⟩
            have hlt_bot : (OddDihedralCell.bot : OddDihedralCell m) < μ := by
              change oddCellRank m .bot < oddCellRank m μ
              have hle : oddCellRank m ν < oddCellRank m μ := hlt
              simp only [oddCellRank] at hle ⊢; omega
            cases ν with
            | bot =>
              cases u; cases v
              rw [hb_bot, hy_mul_ePlus, ite_eq_right (by omega)]; exact zero_mem _
            | top =>
              have hno : ¬ (OddDihedralCell.top : OddDihedralCell m) < μ := by
                change ¬ oddCellRank m .top < oddCellRank m μ
                cases μ <;> simp [oddCellRank]; omega
              exact False.elim (hno hlt)
            | mid k' =>
              have hePlus_ge : ∀ j, 2 * k'.1 + 2 ≤ j → ePlus * y ^ j ∈ L :=
                hePlus_ge_of k'.1 hlt_bot fun j hj hj2m ↦ by
                  change m - (j / 2) < oddCellRank m μ
                  have hlt' : m - k'.1 < oddCellRank m μ := hlt
                  omega
              rcases fin2_eq_zero_or_one u with rfl | rfl <;>
                rcases fin2_eq_zero_or_one v with rfl | rfl
              · rw [hb_mid00, hy_mul_ePlus, ite_eq_left (by omega),
                  ← neg_neg (eMinus * y ^ (2 * k'.1 + 1)), ← hb_mid10 k']
                exact neg_mem (hePlus_mem_L (.mid k') hlt 1 0)
              · rw [hb_mid01, hy_mul_ePlus, ite_eq_left (by omega),
                  show 2 * k'.1 + 1 + 1 = 2 * k'.1 + 2 by omega,
                  ← neg_neg (eMinus * y ^ (2 * k'.1 + 2)), ← hb_mid11 k']
                exact neg_mem (hePlus_mem_L (.mid k') hlt 1 1)
              · rw [hb_mid10, mul_neg, hy_mul_eMinus]; split_ifs
                · exact neg_mem (hePlus_ge _ (by omega))
                · simp
              · rw [hb_mid11, mul_neg, hy_mul_eMinus]; split_ifs
                · exact neg_mem (hePlus_ge _ (by omega))
                · simp
          have hy_in : y ∈ cellularMulSubalgebra bCell μ := by
            refine ⟨hy_pres_L, fun s' ↦ ?_⟩
            cases μ with
            | bot =>
              cases s'
              refine ⟨0, fun t ↦ ?_⟩
              cases t; simp [hb_bot, hy_mul_ePlus, show ¬ (2 * m + 1 < d) by omega]
            | top =>
              cases s'
              refine ⟨0, fun t ↦ ?_⟩
              cases t
              simp only [hb_top, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
              rw [show eMinus = eMinus * y ^ 0 by simp, hy_mul_eMinus]
              split_ifs
              · have h01 : ePlus * y ^ (0 + 1) = bCell ⟨.mid ⟨0, hm_pos⟩, 0, 1⟩ := by
                  simpa using (hb_mid01 ⟨0, hm_pos⟩).symm
                rw [h01]
                exact hePlus_mem_L (.mid ⟨0, hm_pos⟩) (by
                  change oddCellRank m (.mid ⟨0, hm_pos⟩) < oddCellRank m .top
                  simp [oddCellRank]) 0 1
              · exact zero_mem _
            | mid k =>
              have hlt_bot : (OddDihedralCell.bot : OddDihedralCell m) < .mid k := by
                change oddCellRank m .bot < oddCellRank m (.mid k)
                simp [oddCellRank]
              have hePlus_ge : ∀ j, 2 * k.1 + 2 ≤ j → ePlus * y ^ j ∈ L :=
                hePlus_ge_of k.1 hlt_bot fun j hj hj2m ↦ by
                  change m - (j / 2) < m - k.1; omega
              rcases fin2_eq_zero_or_one s' with rfl | rfl
              · refine ⟨fun u ↦ if u = 1 then -1 else 0, fun t ↦ ?_⟩
                rcases fin2_eq_zero_or_one t with rfl | rfl
                · simp [hb_mid00, hy_mul_ePlus, show 2 * k.1 + 1 < d by omega, hb_mid10]
                · simp [hb_mid01, hy_mul_ePlus, show 2 * k.1 + 1 + 1 < d by omega, hb_mid11]
              · refine ⟨0, fun t ↦ ?_⟩
                rcases fin2_eq_zero_or_one t with rfl | rfl
                · simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
                  rw [hb_mid10, mul_neg, hy_mul_eMinus]
                  split_ifs
                  · exact neg_mem (hePlus_ge _ (by omega))
                  · simp
                · simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
                  rw [hb_mid11, mul_neg, hy_mul_eMinus]
                  split_ifs
                  · exact neg_mem (hePlus_ge _ (by omega))
                  · simp
          have hz_in : z ∈ cellularMulSubalgebra bCell μ := by
            rw [hcz_exp]
            exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (pow_mem hy_in i.1) (cz i)
          have hr₁_in : r₁ ∈ cellularMulSubalgebra bCell μ := by
            have hr₁_eq : r₁ = half • (z + y) := by
              dsimp only [z, y, half]
              rw [add_add_sub_cancel, ← two_smul K r₁, smul_smul, mul_comm, h2half, one_smul]
            rw [hr₁_eq]
            exact Subalgebra.smul_mem _ (add_mem hz_in hy_in) half
          rintro x (rfl | rfl)
          · exact hs₀_in
          · exact hr₁_in
        exact (ha_mem.2 s) }
  exact IsCellularWith.of_cellularBasis bCellCB


end DihedralGroup
