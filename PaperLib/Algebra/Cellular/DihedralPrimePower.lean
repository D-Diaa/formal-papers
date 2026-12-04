module

public import PaperLib.Algebra.Cellular.DihedralOddPrime

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Prime-Power Modular Cellularity of Dihedral Group Algebras

Constructive `CellularBasis` and canonical group-inversion cellularity
`CellularAlgebra.IsCellularWith` for finite dihedral group algebras
`MonoidAlgebra K (DihedralGroup (2 ^ a))` over fields `K` of characteristic `2`, together with the
unified prime-power cellularity theorem for arbitrary prime powers `p ^ a` in characteristic `p`.

## Main declarations

* `DihedralGroup.isCellularWith_of_twoPower`: `IsCellularWith` for
  `MonoidAlgebra K (DihedralGroup (2 ^ a))` when `CharP K 2`.
* `DihedralGroup.isCellularWith_of_primePower`: unified prime-power cellularity theorem for
  `MonoidAlgebra K (DihedralGroup (p ^ a))` over any field `K` of prime characteristic `p` and any
  exponent `a : ℕ`.
-/

public section

open Module Submodule MulOpposite Polynomial TauCeti CellularAlgebra

namespace DihedralGroup

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private inductive TwoPowerCell (m : ℕ)
  | bot0
  | bot1
  | mid (k : Fin (m - 1))
  | top1
  | top0
  deriving DecidableEq

private instance instFintypeTwoPowerCell (m : ℕ) : Fintype (TwoPowerCell m) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin (m - 1) ⊕ Unit ⊕ Unit)
    { toFun
        | .inl () => .bot0
        | .inr (.inl ()) => .bot1
        | .inr (.inr (.inl k)) => .mid k
        | .inr (.inr (.inr (.inl ()))) => .top1
        | .inr (.inr (.inr (.inr ()))) => .top0
      invFun
        | .bot0 => .inl ()
        | .bot1 => .inr (.inl ())
        | .mid k => .inr (.inr (.inl k))
        | .top1 => .inr (.inr (.inr (.inl ())))
        | .top0 => .inr (.inr (.inr (.inr ())))
      left_inv := by
        rintro (⟨⟩ | ⟨⟩ | k | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by
        rintro (_ | _ | _ | _ | _) <;> rfl }

private def twoPowerRank (m : ℕ) : TwoPowerCell m → ℕ
  | .bot0 => 0
  | .bot1 => 1
  | .mid k => m - k.1
  | .top1 => m + 1
  | .top0 => m + 2

private instance instPreorderTwoPowerCell (m : ℕ) : Preorder (TwoPowerCell m) :=
  Preorder.lift (twoPowerRank m)

private abbrev TwoPowerFiber {m : ℕ} : TwoPowerCell m → Type
  | .bot0 => Unit
  | .bot1 => Unit
  | .mid _ => Fin 2
  | .top1 => Unit
  | .top0 => Unit

private instance instFintypeTwoPowerFiber {m : ℕ} (μ : TwoPowerCell m) :
    Fintype (TwoPowerFiber μ) :=
  match μ with
  | .bot0 => inferInstanceAs (Fintype Unit)
  | .bot1 => inferInstanceAs (Fintype Unit)
  | .mid _ => inferInstanceAs (Fintype (Fin 2))
  | .top1 => inferInstanceAs (Fintype Unit)
  | .top0 => inferInstanceAs (Fintype Unit)

private def twoPowerEquiv (m : ℕ) (hm : 1 ≤ m) :
    (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) ≃ Bool × (Bool × Fin m) where
  toFun
    | ⟨.bot0, (), ()⟩ => (true, (true, ⟨m - 1, by omega⟩))
    | ⟨.bot1, (), ()⟩ => (true, (false, ⟨m - 1, by omega⟩))
    | ⟨.mid k, 0, 0⟩ => (false, (true, ⟨k.1 + 1, by omega⟩))
    | ⟨.mid k, 0, 1⟩ => (true, (true, ⟨k.1, by omega⟩))
    | ⟨.mid k, 1, 0⟩ => (false, (false, ⟨k.1 + 1, by omega⟩))
    | ⟨.mid k, 1, 1⟩ => (true, (false, ⟨k.1, by omega⟩))
    | ⟨.top1, (), ()⟩ => (false, (true, ⟨0, by omega⟩))
    | ⟨.top0, (), ()⟩ => (false, (false, ⟨0, by omega⟩))
  invFun
    | (true, (true, ⟨i, hi⟩)) =>
      if h : i = m - 1 then ⟨.bot0, (), ()⟩ else ⟨.mid ⟨i, by omega⟩, 0, 1⟩
    | (true, (false, ⟨i, hi⟩)) =>
      if h : i = m - 1 then ⟨.bot1, (), ()⟩ else ⟨.mid ⟨i, by omega⟩, 1, 1⟩
    | (false, (true, ⟨0, _⟩)) => ⟨.top1, (), ()⟩
    | (false, (true, ⟨i + 1, hi⟩)) => ⟨.mid ⟨i, by omega⟩, 0, 0⟩
    | (false, (false, ⟨0, _⟩)) => ⟨.top0, (), ()⟩
    | (false, (false, ⟨i + 1, hi⟩)) => ⟨.mid ⟨i, by omega⟩, 1, 0⟩
  left_inv x := by
    rcases x with ⟨μ, s, t⟩
    cases μ with
    | bot0 => cases s; cases t; simp
    | bot1 => cases s; cases t; simp
    | top1 => cases s; cases t; rfl
    | top0 => cases s; cases t; rfl
    | mid k =>
      fin_cases s <;> fin_cases t <;> dsimp only
      · rfl
      · rw [dite_eq_right (by omega)]; rfl
      · rfl
      · rw [dite_eq_right (by omega)]; rfl
  right_inv p := by
    rcases p with ⟨b1, b2, ⟨i, hi⟩⟩
    cases b1 <;> cases b2
    · rcases i with _ | i <;> simp
    · rcases i with _ | i <;> simp
    · dsimp only; split_ifs with h <;> simp [h]
    · dsimp only; split_ifs with h <;> simp [h]

private theorem twoPower_pos_cellularWith {K : Type*} [Field K] [CharP K 2] (a : ℕ)
    (ha : 1 ≤ a) :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (2 ^ a))) := by
  classical
  let d := 2 ^ a
  have : NeZero d := ⟨pow_ne_zero a (by norm_num)⟩
  let m := 2 ^ (a - 1)
  have hd_eq : 2 * m = d := by
    dsimp only [d, m]
    rw [← pow_succ', Nat.sub_add_cancel ha]
  have hm_ge1 : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  let A := MonoidAlgebra K (DihedralGroup d)
  have h2K : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hadd_self (u : A) : u + u = 0 := by rw [← two_smul K u, h2K, zero_smul]
  have hchar2_A (u : A) : -u = u := (eq_neg_of_add_eq_zero_left (hadd_self u)).symm
  have hneg_add (u v : A) : u - v = u + v := by rw [sub_eq_add_neg, hchar2_A]
  let r₁ : A := MonoidAlgebra.single (r (1 : ZMod d)) 1
  let r₁Inv : A := MonoidAlgebra.single (r (-1 : ZMod d)) 1
  let s₀ : A := MonoidAlgebra.single (sr (0 : ZMod d)) 1
  let s₁ : A := MonoidAlgebra.single (sr (1 : ZMod d)) 1
  let x : A := 1 + r₁
  let xp : A := 1 + r₁Inv
  let u₀ : A := 1 + s₀
  let u₁ : A := 1 + s₁
  let y : A := r₁ + r₁Inv
  have hr₁_inv : r₁ * r₁Inv = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, add_neg_cancel, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr₁Inv_r₁ : r₁Inv * r₁ = 1 := by
    dsimp only [r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, r_mul_r, neg_add_cancel, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hr₁_comm : r₁ * r₁Inv = r₁Inv * r₁ := hr₁_inv.trans hr₁Inv_r₁.symm
  have hr₁_pow_d : r₁ ^ d = 1 := by
    dsimp only [r₁]
    rw [MonoidAlgebra.single_pow, one_pow]
    have hd_r : (r (1 : ZMod d)) ^ d = 1 := by
      have hmul : ∀ t : ℕ, (r (1 : ZMod d)) ^ t = r (t : ZMod d) := by
        intro t
        induction t with
        | zero => simp [r_zero]
        | succ t ih => rw [pow_succ, ih, r_mul_r, Nat.cast_add, Nat.cast_one]
      rw [hmul d]
      simp [r_zero]
    rw [hd_r, MonoidAlgebra.one_def]
  have hs₁_sq : s₁ * s₁ = 1 := by
    dsimp only [s₁]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, sub_self, mul_one, r_zero,
      ← MonoidAlgebra.one_def]
  have hu₁_sq : u₁ * u₁ = 0 := by
    dsimp only [u₁]
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hs₁_sq]
    calc 1 + s₁ + (s₁ + 1) = (1 + 1) + (s₁ + s₁) := by abel
      _ = 0 := by rw [hadd_self 1, hadd_self s₁, add_zero]
  have hr₁_s₁ : r₁ * s₁ = s₀ := by
    dsimp only [r₁, s₁, s₀]
    rw [MonoidAlgebra.single_mul_single, r_mul_sr, sub_self, mul_one]
  have hs₁_r₁Inv : s₁ * r₁Inv = s₀ := by
    dsimp only [s₁, r₁Inv, s₀]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, add_neg_cancel, mul_one]
  have hs₁_r₁_s₁ : s₁ * r₁ * s₁ = r₁Inv := by
    dsimp only [s₁, r₁, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, sr_mul_r, sr_mul_sr,
      mul_one, mul_one]
    congr 1; ring_nf
  have hr₁_s₀ : r₁ * s₀ = MonoidAlgebra.single (sr (-1 : ZMod d)) 1 := by
    dsimp only [r₁, s₀]
    rw [MonoidAlgebra.single_mul_single, r_mul_sr, zero_sub, mul_one]
  have hs₁_s₀ : s₁ * s₀ = r₁Inv := by
    dsimp only [s₁, s₀, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, sr_mul_sr, zero_sub, mul_one]
  have hr₁Inv_s₁ : r₁Inv * s₁ = MonoidAlgebra.single (sr (2 : ZMod d)) 1 := by
    dsimp only [r₁Inv, s₁]
    rw [MonoidAlgebra.single_mul_single, r_mul_sr, mul_one, sub_neg_eq_add]
    congr 1; ring_nf
  have hs₁_r₁ : s₁ * r₁ = MonoidAlgebra.single (sr (2 : ZMod d)) 1 := by
    dsimp only [s₁, r₁]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, mul_one]
    ring_nf
  have hs₀_r₁ : s₀ * r₁ = s₁ := by
    dsimp only [s₀, r₁, s₁]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]
  have hs₀_r₁Inv : s₀ * r₁Inv = MonoidAlgebra.single (sr (-1 : ZMod d)) 1 := by
    dsimp only [s₀, r₁Inv]
    rw [MonoidAlgebra.single_mul_single, sr_mul_r, zero_add, mul_one]
  have hr₁_y : r₁ * y = y * r₁ := by
    simp only [y, mul_add, add_mul, hr₁_inv, hr₁Inv_r₁]
  have hs₀_y : s₀ * y = y * s₀ := by
    simp only [y, mul_add, add_mul, hs₀_r₁, hs₀_r₁Inv, hr₁_s₀,
      show r₁Inv * s₀ = s₁ by rw [← hr₁_s₁, ← mul_assoc, hr₁Inv_r₁, one_mul]]
    abel
  have hy_comm (b : A) : y * b = b * y := by
    have htop_adjoin : Algebra.adjoin K ({s₀, r₁} : Set A) = ⊤ :=
      adjoin_sr_r_eq_top K d
    have hb_top : b ∈ (⊤ : Subalgebra K A) := trivial
    rw [← htop_adjoin] at hb_top
    refine Algebra.adjoin_induction (fun g hg ↦ ?_) (fun k ↦ by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, one_mul, mul_one])
      (fun a₁ a₂ _ _ h1 h2 ↦ by rw [mul_add y a₁ a₂, add_mul a₁ a₂ y, h1, h2])
      (fun a₁ a₂ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]) hb_top
    rcases hg with rfl | rfl
    · exact hs₀_y.symm
    · exact hr₁_y.symm
  have hy_pow_comm (k : ℕ) (b : A) : y ^ k * b = b * y ^ k :=
    (Commute.pow_left (hy_comm b) k).eq
  have hr₁_x : r₁ = 1 + x := by
    dsimp only [x]
    rw [← add_assoc, hadd_self 1, zero_add]
  have hx_sq : x * x = r₁ * y := by
    have hsq : x * x = 1 + r₁ * r₁ := by
      dsimp only [x]
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
      calc 1 + r₁ + (r₁ + r₁ * r₁) = 1 + (r₁ + r₁) + r₁ * r₁ := by abel
        _ = 1 + r₁ * r₁ := by rw [hadd_self r₁, add_zero]
    rw [hsq, show r₁ * y = 1 + r₁ * r₁ by dsimp only [y]; rw [mul_add, hr₁_inv, add_comm]]
  have hx_comm_r₁Inv : Commute r₁Inv x := by
    change r₁Inv * x = x * r₁Inv
    dsimp only [x]; rw [mul_add, add_mul, mul_one, one_mul, hr₁_comm.symm]
  have hx2_comm_r₁Inv : Commute r₁Inv (x ^ 2) := hx_comm_r₁Inv.pow_right 2
  have hy_eq_r₁Inv_x2 : y = r₁Inv * x ^ 2 := by
    rw [sq, hx_sq, ← mul_assoc, hr₁Inv_r₁, one_mul]
  have hx_pow_d : x ^ d = 0 := by
    have hXpow : (X - 1 : K[X]) ^ d = X ^ d - 1 := by
      have : CharP K[X] 2 := Polynomial.charP
      simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := a) (x := X) (y := 1))
    have hev := congrArg (Polynomial.aeval r₁) hXpow
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, hr₁_pow_d, sub_self] at hev
    rw [show x = r₁ - 1 by rw [hneg_add, add_comm], hev]
  have hy_pow_m : y ^ m = 0 := by
    rw [hy_eq_r₁Inv_x2, hx2_comm_r₁Inv.mul_pow, ← pow_mul, hd_eq, hx_pow_d, mul_zero]
  have hxd1 : x ^ (d - 1) ≠ 0 := by
    have hXpow : (1 - X : K[X]) ^ d = 1 - X ^ d := by
      have : CharP K[X] 2 := Polynomial.charP
      simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := a) (x := 1) (y := X))
    have hpoly : (1 - X : K[X]) ^ (d - 1) = ∑ j ∈ Finset.range d, X ^ j := by
      have hne : (1 - X : K[X]) ≠ 0 := by
        intro h0
        have h1 := congrArg (·.eval 0) h0
        simp at h1
      refine mul_left_cancel₀ hne ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hXpow, ← geom_sum_mul_neg X d, mul_comm]
    have hev := congrArg (Polynomial.aeval r₁) hpoly
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X, map_sum] at hev
    rw [← Fin.sum_univ_eq_sum_range] at hev
    have hr₁_pow (j : Fin d) : r₁ ^ j.1 = MonoidAlgebra.single (r (j.1 : ZMod d)) 1 := by
      dsimp only [r₁]
      rw [MonoidAlgebra.single_pow, one_pow]
      congr 1
      induction j.1 with
      | zero => simp [r_zero]
      | succ k ih => rw [pow_succ, ih, r_mul_r, Nat.cast_add, Nat.cast_one]
    let eFin : Fin d ≃ ZMod d :=
      { toFun := fun j ↦ (j.1 : ZMod d)
        invFun := fun k ↦ ⟨k.val, ZMod.val_lt k⟩
        left_inv := fun j ↦ by ext; exact ZMod.val_natCast_of_lt j.2
        right_inv := fun k ↦ ZMod.natCast_zmod_val k }
    have he2 : (1 - r₁) ^ (d - 1) = ∑ k : ZMod d, MonoidAlgebra.single (r k) (1 : K) := by
      rw [hev]
      simp_rw [hr₁_pow]
      exact Fintype.sum_equiv eFin _ _ fun _ ↦ rfl
    rw [show x = 1 - r₁ from (hneg_add 1 r₁).symm]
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
    rw [he2, hcoeff_sum, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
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
  let rSpan : Submodule K A :=
    span K (Set.range fun j : ZMod d ↦ MonoidAlgebra.single (r j) (1 : K))
  have hrSpan_mul : ∀ a₁ ∈ rSpan, ∀ a₂ ∈ rSpan, a₁ * a₂ ∈ rSpan := by
    intro a₁ ha₁ a₂ ha₂
    refine span_induction (fun _ hx₁ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact smul_mem _ _ h1) ha₁
    rcases hx₁ with ⟨ja, rfl⟩
    refine span_induction (fun _ hx₂ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact smul_mem _ _ h1) ha₂
    rcases hx₂ with ⟨jb, rfl⟩
    rw [MonoidAlgebra.single_mul_single, r_mul_r, one_mul]
    exact subset_span ⟨ja + jb, rfl⟩
  have hone_rSpan : (1 : A) ∈ rSpan := by
    rw [MonoidAlgebra.one_def, ← r_zero]; exact subset_span ⟨0, rfl⟩
  have hr₁_rSpan : r₁ ∈ rSpan := subset_span ⟨1, rfl⟩
  have hr₁Inv_rSpan : r₁Inv ∈ rSpan := subset_span ⟨-1, rfl⟩
  have hx_rSpan : x ∈ rSpan := add_mem hone_rSpan hr₁_rSpan
  have hy_rSpan : y ∈ rSpan := add_mem hr₁_rSpan hr₁Inv_rSpan
  have hy_pow_rSpan (k : ℕ) : y ^ k ∈ rSpan := by
    induction k with
    | zero => simpa using hone_rSpan
    | succ k ih => rw [pow_succ]; exact hrSpan_mul _ ih _ hy_rSpan
  have hx_pow_rSpan (k : ℕ) : x ^ k ∈ rSpan := by
    induction k with
    | zero => simpa using hone_rSpan
    | succ k ih => rw [pow_succ]; exact hrSpan_mul _ ih _ hx_rSpan
  have hrSpan_coeff_sr : ∀ u ∈ rSpan, ∀ k : ZMod d, u.coeff (sr k) = 0 := by
    intro u hu
    refine span_induction (fun _ hx k ↦ ?_) (fun k ↦ by simp)
      (fun a₁ a₂ _ _ h1 h2 k ↦ by
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
      (fun c a₁ _ h1 k ↦ by
        rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hu
    rcases hx with ⟨j, rfl⟩
    simp [MonoidAlgebra.coeff_single]
  have hrSpan_s₁_coeff_r : ∀ v ∈ rSpan, ∀ k : ZMod d, (v * s₁).coeff (r k) = 0 := by
    intro v hv
    refine span_induction (fun _ hx k ↦ ?_) (fun k ↦ by simp)
      (fun a₁ a₂ _ _ h1 h2 k ↦ by
        rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 k, h2 k, add_zero])
      (fun c a₁ _ h1 k ↦ by
        rw [smul_mul_assoc, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1 k, smul_zero]) hv
    rcases hx with ⟨j, rfl⟩
    dsimp only [s₁]
    rw [MonoidAlgebra.single_mul_single, r_mul_sr, mul_one]
    simp [MonoidAlgebra.coeff_single]
  have hsplit_rSpan_u₁ : ∀ u ∈ rSpan, ∀ v ∈ rSpan, u + v * u₁ = 0 → u = 0 ∧ v = 0 := by
    intro u hu v hv huv
    have hvs₁_eq : v * s₁ = 0 := by
      refine MonoidAlgebra.ext <| Finsupp.ext fun g ↦ ?_
      rcases g with k | k
      · exact hrSpan_s₁_coeff_r v hv k
      · have hsum : u + v + v * s₁ = 0 := by
          simpa only [u₁, mul_add, mul_one, ← add_assoc] using huv
        have h0 := congrArg (·.coeff (sr k)) hsum
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hrSpan_coeff_sr _ (add_mem hu hv) k,
          zero_add] at h0
        exact h0
    have hv0 : v = 0 := by
      calc v = v * (s₁ * s₁) := by rw [hs₁_sq, mul_one]
        _ = (v * s₁) * s₁ := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hvs₁_eq, zero_mul]
    exact ⟨by simpa [hv0] using huv, hv0⟩
  let rBasisFun : Bool × Fin m → A := fun p ↦ if p.1 then x * y ^ p.2.1 else y ^ p.2.1
  have hrBasis_linInd : LinearIndependent K rBasisFun := by
    let deg : Bool × Fin m → ℕ := fun p ↦ 2 * p.2.1 + if p.1 then 1 else 0
    have hdeg_lt (p : Bool × Fin m) : deg p < d := by
      dsimp only [deg]
      cases p.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hdeg_inj : Function.Injective deg := by
      intro ⟨b1, j1⟩ ⟨b2, j2⟩ h
      dsimp only [deg] at h
      cases b1 <;> cases b2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        first | omega | (congr 1; ext; omega)
    have hrBasis_eq (p : Bool × Fin m) : rBasisFun p = r₁Inv ^ p.2.1 * x ^ deg p := by
      cases hb : p.1
      · simp only [rBasisFun, deg, hb, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hy_eq_r₁Inv_x2, hx2_comm_r₁Inv.mul_pow, ← pow_mul]
      · simp only [rBasisFun, deg, hb, ↓reduceIte]
        rw [hy_eq_r₁Inv_x2, hx2_comm_r₁Inv.mul_pow, ← pow_mul, ← mul_assoc,
          (hx_comm_r₁Inv.pow_left p.2.1).symm.eq, mul_assoc, ← pow_succ']
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra! hex
    have hne : ((s.filter fun p ↦ c p ≠ 0).image deg).Nonempty := by
      obtain ⟨p, hp, hcp⟩ := hex
      exact ⟨deg p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hcp⟩)⟩
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := ((s.filter fun p ↦ c p ≠ 0).image deg).exists_minimal hne
    obtain ⟨p₀, hp₀_mem, hp₀_deg⟩ := Finset.mem_image.mp hk₀_mem
    have hcp₀ : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
    have hlt_zero : ∀ q ∈ s, deg q < deg p₀ → c q = 0 := by
      intro q hq hlt
      by_contra hcq
      have hq_img : deg q ∈ (s.filter fun p ↦ c p ≠ 0).image deg :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hcq⟩)
      rw [hp₀_deg] at hlt
      exact hlt.not_ge (@hk₀_min (deg q) hq_img hlt.le)
    have hmul : x ^ (d - 1 - deg p₀) * ∑ p ∈ s, c p • rBasisFun p =
        c p₀ • (r₁Inv ^ p₀.2.1 * x ^ (d - 1)) := by
      rw [Finset.mul_sum, Finset.sum_eq_single p₀]
      · rw [mul_smul_comm, hrBasis_eq p₀, ← mul_assoc,
          ((hx_comm_r₁Inv.pow_left p₀.2.1).pow_right (d - 1 - deg p₀)).symm.eq,
          mul_assoc, ← pow_add]
        congr 3
        have := hdeg_lt p₀
        omega
      · intro q hq hne_q
        rcases lt_or_gt_of_ne (fun hdeg_eq ↦ hne_q (hdeg_inj hdeg_eq)) with hlt | hgt
        · rw [hlt_zero q hq hlt, zero_smul, mul_zero]
        · rw [mul_smul_comm, hrBasis_eq q, ← mul_assoc,
            ((hx_comm_r₁Inv.pow_left q.2.1).pow_right (d - 1 - deg p₀)).symm.eq,
            mul_assoc, ← pow_add]
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show d ≤ (d - 1 - deg p₀) + deg q by
            have := hdeg_lt p₀; omega)
          rw [ht, pow_add, hx_pow_d, zero_mul, mul_zero, smul_zero]
      · intro hnp₀; exact False.elim (hnp₀ (Finset.mem_filter.mp hp₀_mem).1)
    rw [hsum, mul_zero] at hmul
    have hnz : r₁Inv ^ p₀.2.1 * x ^ (d - 1) ≠ 0 := by
      have hunit : IsUnit (r₁Inv ^ p₀.2.1) := by
        refine ⟨⟨r₁Inv ^ p₀.2.1, r₁ ^ p₀.2.1, ?_, ?_⟩, rfl⟩
        · rw [← Commute.mul_pow hr₁_comm.symm, hr₁Inv_r₁, one_pow]
        · rw [← Commute.mul_pow hr₁_comm, hr₁_inv, one_pow]
      intro h0
      exact hxd1 (hunit.mul_right_eq_zero.mp h0)
    exact hcp₀ (smul_eq_zero_iff_left hnz |>.mp hmul.symm)
  let c₁₁ : A := u₁
  let c₀₁ : A := x * u₁
  let c₁₀ : A := u₁ * xp
  let c₀₀ : A := x * u₁ * xp
  have hc₁₀_eq : c₁₀ = y + x * u₁ := by
    refine eq_of_sub_eq_zero ?_
    rw [hneg_add]
    dsimp only [c₁₀, u₁, xp, x, y]
    rw [add_mul 1 s₁ (1 + r₁Inv), one_mul, mul_add s₁ 1 r₁Inv, mul_one, hs₁_r₁Inv,
      add_mul 1 r₁ (1 + s₁), one_mul, mul_add r₁ 1 s₁, mul_one, hr₁_s₁]
    calc 1 + r₁Inv + (s₁ + s₀) + (r₁ + r₁Inv + (1 + s₁ + (r₁ + s₀)))
        = (1 + 1) + (r₁ + r₁) + (r₁Inv + r₁Inv) + (s₁ + s₁) + (s₀ + s₀) := by abel
      _ = 0 := by
          rw [hadd_self 1, hadd_self r₁, hadd_self r₁Inv, hadd_self s₁, hadd_self s₀]; simp
  have hc₀₀_eq : c₀₀ = x * y + x ^ 2 * u₁ := by
    dsimp only [c₀₀]
    rw [mul_assoc, show u₁ * xp = c₁₀ from rfl, hc₁₀_eq, mul_add, ← mul_assoc, sq]
  have hu₀_eq : u₀ = x + r₁ * u₁ := by
    dsimp only [u₀, x, u₁]
    rw [mul_add, mul_one, hr₁_s₁]
    calc 1 + s₀ = 1 + (r₁ + r₁) + s₀ := by rw [hadd_self r₁, add_zero]
      _ = 1 + r₁ + (r₁ + s₀) := by abel
  let bFun : (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) → A
    | ⟨.bot0, (), ()⟩ => y ^ (m - 1) * c₀₁
    | ⟨.bot1, (), ()⟩ => y ^ (m - 1) * c₁₁
    | ⟨.mid k, 0, 0⟩ => y ^ k.1 * c₀₀
    | ⟨.mid k, 0, 1⟩ => y ^ k.1 * c₀₁
    | ⟨.mid k, 1, 0⟩ => y ^ k.1 * c₁₀
    | ⟨.mid k, 1, 1⟩ => y ^ k.1 * c₁₁
    | ⟨.top1, (), ()⟩ => u₀
    | ⟨.top0, (), ()⟩ => 1
  have hb_linInd : LinearIndependent K bFun := by
    let pPart : (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) → A
      | ⟨.bot0, (), ()⟩ => 0
      | ⟨.bot1, (), ()⟩ => 0
      | ⟨.mid k, 0, 0⟩ => x * y ^ (k.1 + 1)
      | ⟨.mid k, 0, 1⟩ => 0
      | ⟨.mid k, 1, 0⟩ => y ^ (k.1 + 1)
      | ⟨.mid k, 1, 1⟩ => 0
      | ⟨.top1, (), ()⟩ => x
      | ⟨.top0, (), ()⟩ => 1
    let qPart : (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) → A
      | ⟨.bot0, (), ()⟩ => x * y ^ (m - 1)
      | ⟨.bot1, (), ()⟩ => y ^ (m - 1)
      | ⟨.mid k, 0, 0⟩ => x ^ 2 * y ^ k.1
      | ⟨.mid k, 0, 1⟩ => x * y ^ k.1
      | ⟨.mid k, 1, 0⟩ => x * y ^ k.1
      | ⟨.mid k, 1, 1⟩ => y ^ k.1
      | ⟨.top1, (), ()⟩ => r₁
      | ⟨.top0, (), ()⟩ => 0
    have hp_mem : ∀ idx, pPart idx ∈ rSpan := by
      rintro ⟨μ, s, t⟩
      cases μ with
      | bot0 => exact zero_mem _
      | bot1 => exact zero_mem _
      | top1 => exact hx_rSpan
      | top0 => exact hone_rSpan
      | mid k =>
        fin_cases s <;> fin_cases t
        · exact hrSpan_mul _ hx_rSpan _ (hy_pow_rSpan _)
        · exact zero_mem _
        · exact hy_pow_rSpan _
        · exact zero_mem _
    have hq_mem : ∀ idx, qPart idx ∈ rSpan := by
      rintro ⟨μ, s, t⟩
      cases μ with
      | bot0 => exact hrSpan_mul _ hx_rSpan _ (hy_pow_rSpan _)
      | bot1 => exact hy_pow_rSpan _
      | top1 => exact hr₁_rSpan
      | top0 => exact zero_mem _
      | mid k =>
        fin_cases s <;> fin_cases t
        · exact hrSpan_mul _ (hx_pow_rSpan 2) _ (hy_pow_rSpan _)
        · exact hrSpan_mul _ hx_rSpan _ (hy_pow_rSpan _)
        · exact hrSpan_mul _ hx_rSpan _ (hy_pow_rSpan _)
        · exact hy_pow_rSpan _
    have hb_eq_pq : ∀ idx, bFun idx = pPart idx + qPart idx * u₁ := by
      rintro ⟨μ, s, t⟩
      cases μ with
      | bot0 =>
        cases s; cases t
        simp only [bFun, pPart, qPart, zero_add]
        dsimp only [c₀₁]
        rw [← mul_assoc, hy_pow_comm (m - 1) x]
      | bot1 => cases s; cases t; simp [bFun, pPart, qPart, c₁₁]
      | top1 => cases s; cases t; exact hu₀_eq
      | top0 => cases s; cases t; simp [bFun, pPart, qPart]
      | mid k =>
        fin_cases s <;> fin_cases t
        · simp only [bFun, pPart, qPart, hc₀₀_eq, mul_add]
          congr 1
          · rw [← mul_assoc, hy_pow_comm k.1 x, mul_assoc, ← pow_succ]
          · rw [← mul_assoc, hy_pow_comm k.1 (x ^ 2)]
        · simp only [bFun, pPart, qPart, zero_add]
          dsimp only [c₀₁]
          rw [← mul_assoc, hy_pow_comm k.1 x]
        · simp only [bFun, pPart, qPart, hc₁₀_eq, mul_add, ← pow_succ]
          rw [← mul_assoc, hy_pow_comm k.1 x]
        · simp [bFun, pPart, qPart, c₁₁]
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hsplit : (∑ idx, c idx • pPart idx) + (∑ idx, c idx • qPart idx) * u₁ = 0 := by
      have h1 : ∑ idx, c idx • bFun idx =
          (∑ idx, c idx • pPart idx) + (∑ idx, c idx • qPart idx) * u₁ := by
        simp_rw [hb_eq_pq, smul_add, Finset.sum_add_distrib, Finset.sum_mul, smul_mul_assoc]
      rwa [← h1]
    have ⟨hp0, hq0⟩ := hsplit_rSpan_u₁
      (∑ idx, c idx • pPart idx) (sum_mem fun idx _ ↦ smul_mem _ _ (hp_mem idx))
      (∑ idx, c idx • qPart idx) (sum_mem fun idx _ ↦ smul_mem _ _ (hq_mem idx)) hsplit
    let ePQ := twoPowerEquiv m hm_ge1
    have hc_p (p : Bool × Fin m) : c (ePQ.symm (false, p)) = 0 := by
      let c' : Bool × Fin m → K := fun q ↦ c (ePQ.symm (false, q))
      have hsum_c' : ∑ q : Bool × Fin m, c' q • rBasisFun q = 0 := by
        have hsub : ∑ idx, c idx • pPart idx = ∑ q : Bool × Fin m, c' q • rBasisFun q := by
          rw [← Fintype.sum_equiv ePQ.symm
            (fun q ↦ c (ePQ.symm q) • pPart (ePQ.symm q))
            (fun idx ↦ c idx • pPart idx) fun _ ↦ rfl]
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          have htrue_zero : ∑ q : Bool × Fin m,
              c (ePQ.symm (true, q)) • pPart (ePQ.symm (true, q)) = 0 :=
            Finset.sum_eq_zero fun ⟨b, ⟨i, hi⟩⟩ _ ↦ by
              cases b <;> simp only [ePQ, twoPowerEquiv, Equiv.coe_fn_symm_mk] <;>
                split_ifs <;> simp [pPart]
          rw [htrue_zero, zero_add]
          refine Finset.sum_congr rfl fun ⟨b, ⟨i, hi⟩⟩ _ ↦ ?_
          cases b <;> rcases i with _ | i <;>
            (dsimp only [c', rBasisFun, pPart, ePQ, twoPowerEquiv, Equiv.coe_fn_symm_mk]; simp)
        rwa [← hsub]
      exact (Fintype.linearIndependent_iff.mp hrBasis_linInd) c' hsum_c' p
    have hq_simp : ∑ idx, c idx • qPart idx =
        ∑ q : Bool × Fin m, c (ePQ.symm (true, q)) • rBasisFun q := by
      rw [← Fintype.sum_equiv ePQ.symm
        (fun q ↦ c (ePQ.symm q) • qPart (ePQ.symm q))
        (fun idx ↦ c idx • qPart idx) fun _ ↦ rfl]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse_zero : ∑ q : Bool × Fin m,
          c (ePQ.symm (false, q)) • qPart (ePQ.symm (false, q)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [hc_p q, zero_smul]
      rw [hfalse_zero, add_zero]
      refine Finset.sum_congr rfl fun ⟨b, ⟨i, hi⟩⟩ _ ↦ ?_
      cases b <;> simp only [ePQ, twoPowerEquiv, Equiv.coe_fn_symm_mk] <;> split_ifs with hi'
      · subst hi'; simp [rBasisFun, qPart]
      · simp [rBasisFun, qPart]
      · subst hi'; simp [rBasisFun, qPart]
      · simp [rBasisFun, qPart]
    rw [hq_simp] at hq0
    have hc_q (p : Bool × Fin m) : c (ePQ.symm (true, p)) = 0 :=
      (Fintype.linearIndependent_iff.mp hrBasis_linInd) _ hq0 p
    intro idx
    rw [← ePQ.symm_apply_apply idx]
    rcases ePQ idx with ⟨b1, q⟩
    cases b1
    · exact hc_p q
    · exact hc_q q
  have hfinrank_A : Module.finrank K A =
      Fintype.card (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (DihedralGroup d) K),
      DihedralGroup.card, Fintype.card_congr (twoPowerEquiv m hm_ge1),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  let bCell : Basis (Σ μ : TwoPowerCell m, TwoPowerFiber μ × TwoPowerFiber μ) K A :=
    basisOfLinearIndependentOfCardEqFinrank' bFun hb_linInd hfinrank_A.symm
  have hb_apply (idx) : bCell idx = bFun idx :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' bFun hb_linInd hfinrank_A.symm) idx
  have hinv_r₁ : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) r₁).unop = r₁Inv := by
    dsimp only [r₁, r₁Inv]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r]
  have hinv_r₁Inv : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) r₁Inv).unop = r₁ := by
    dsimp only [r₁, r₁Inv]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_r, neg_neg]
  have hinv_s₀ : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) s₀).unop = s₀ := by
    dsimp only [s₀]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
  have hinv_s₁ : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) s₁).unop = s₁ := by
    dsimp only [s₁]; rw [PaperLib.MonoidAlgebra.unop_invOpEquiv_single, inv_sr]
  have hinv_x : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) x).unop = xp := by
    dsimp only [x, xp]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hinv_r₁]
  have hinv_xp : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) xp).unop = x := by
    dsimp only [x, xp]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hinv_r₁Inv]
  have hinv_u₀ : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) u₀).unop = u₀ := by
    dsimp only [u₀]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hinv_s₀]
  have hinv_u₁ : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) u₁).unop = u₁ := by
    dsimp only [u₁]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hinv_s₁]
  have hinv_y : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) y).unop = y := by
    dsimp only [y]
    rw [map_add, MulOpposite.unop_add, hinv_r₁, hinv_r₁Inv, add_comm]
  have hinv_y_pow (k : ℕ) :
      (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) (y ^ k)).unop = y ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, MulOpposite.unop_mul, ih, hinv_y]
      exact hy_pow_comm k y
  have hinv_c11 : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) c₁₁).unop = c₁₁ := hinv_u₁
  have hinv_c01 : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) c₀₁).unop = c₁₀ := by
    dsimp only [c₀₁, c₁₀]
    rw [map_mul, MulOpposite.unop_mul, hinv_u₁, hinv_x]
  have hinv_c10 : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) c₁₀).unop = c₀₁ := by
    dsimp only [c₀₁, c₁₀]
    rw [map_mul, MulOpposite.unop_mul, hinv_xp, hinv_u₁]
  have hinv_c00 : (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d) c₀₀).unop = c₀₀ := by
    dsimp only [c₀₀]
    rw [mul_assoc, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, hinv_xp, hinv_u₁,
      hinv_x, mul_assoc]
  have hx_c11 : x * c₁₁ = c₀₁ := rfl
  have hx_c10 : x * c₁₀ = c₀₀ := (mul_assoc x u₁ xp).symm
  have hx_c01 : x * c₀₁ = y * (c₁₁ + c₀₁) := by
    change x * (x * u₁) = y * (u₁ + x * u₁)
    rw [← mul_assoc, hx_sq, hr₁_y, mul_assoc, hr₁_x, add_mul 1 x u₁, one_mul]
  have hx_c00 : x * c₀₀ = y * (c₁₀ + c₀₀) := by
    change x * (x * u₁ * xp) = y * (u₁ * xp + x * u₁ * xp)
    rw [mul_assoc x u₁ xp, ← mul_assoc x x (u₁ * xp), hx_sq, hr₁_y, mul_assoc, hr₁_x,
      add_mul 1 x (u₁ * xp), one_mul]
  have hu₁_c11 : u₁ * c₁₁ = 0 := hu₁_sq
  have hu₁_c10 : u₁ * c₁₀ = 0 := by
    dsimp only [c₁₀]
    rw [← mul_assoc, hu₁_sq, zero_mul]
  have hu₁_c01 : u₁ * c₀₁ = y * c₁₁ := by
    dsimp only [c₀₁, c₁₁, u₁, x, y]
    rw [add_mul 1 s₁, one_mul, add_mul 1 r₁, one_mul, mul_add r₁ 1 s₁, mul_one, hr₁_s₁,
      mul_add s₁ (1 + s₁) (r₁ + s₀), mul_add s₁ 1 s₁, mul_one, hs₁_sq,
      mul_add s₁ r₁ s₀, hs₁_r₁, hs₁_s₀,
      add_mul r₁ r₁Inv (1 + s₁), mul_add r₁ 1 s₁, mul_one, hr₁_s₁,
      mul_add r₁Inv 1 s₁, mul_one, hr₁Inv_s₁]
    calc 1 + s₁ + (r₁ + s₀) + (s₁ + 1 + (MonoidAlgebra.single (sr 2) 1 + r₁Inv))
        = (1 + 1) + (s₁ + s₁) + (r₁ + s₀ + (r₁Inv + MonoidAlgebra.single (sr 2) 1)) := by abel
      _ = r₁ + s₀ + (r₁Inv + MonoidAlgebra.single (sr 2) 1) := by
          rw [hadd_self 1, hadd_self s₁]; simp
  have hu₁_c00 : u₁ * c₀₀ = y * c₁₀ := by
    dsimp only [c₀₀, c₁₀]
    rw [← mul_assoc, show u₁ * (x * u₁) = y * c₁₁ from hu₁_c01, mul_assoc]
  have hx_u₀ : x * u₀ = c₀₀ + c₁₀ := by
    have hc_sum : c₀₀ + c₁₀ = r₁ * u₁ * xp := by
      dsimp only [c₀₀, c₁₀]
      rw [mul_assoc x u₁ xp, ← add_one_mul x (u₁ * xp), add_comm x 1, ← hr₁_x, mul_assoc]
    rw [hc_sum]
    dsimp only [x, u₀, u₁, xp]
    rw [add_mul 1 r₁ (1 + s₀), one_mul, mul_add r₁ 1 s₀, mul_one, hr₁_s₀,
      mul_add r₁ 1 s₁, mul_one, hr₁_s₁, add_mul r₁ s₀ (1 + r₁Inv),
      mul_add r₁ 1 r₁Inv, mul_one, hr₁_inv, mul_add s₀ 1 r₁Inv, mul_one, hs₀_r₁Inv]
    abel
  have hu₁_u₀ : u₁ * u₀ = c₁₀ := by
    dsimp only [u₁, u₀, c₁₀, xp]
    rw [add_mul 1 s₁ (1 + s₀), one_mul, mul_add s₁ 1 s₀, mul_one, hs₁_s₀,
      add_mul 1 s₁ (1 + r₁Inv), one_mul, mul_add s₁ 1 r₁Inv, mul_one, hs₁_r₁Inv]
    abel
  have hx_1 : x * 1 = u₀ + c₁₁ + c₀₁ := by
    have hr₁u₁ : r₁ * u₁ = c₁₁ + c₀₁ := by
      rw [hr₁_x, add_mul, one_mul]
    rw [mul_one, hu₀_eq, hr₁u₁]
    calc x = x + ((c₁₁ + c₀₁) + (c₁₁ + c₀₁)) := by rw [hadd_self (c₁₁ + c₀₁), add_zero]
      _ = x + (c₁₁ + c₀₁) + c₁₁ + c₀₁ := by abel
  have hy_c_in_L_of (ν : TwoPowerCell m) (k0 : ℕ)
      (hbot0 : (TwoPowerCell.bot0 : TwoPowerCell m) < ν)
      (hbot1 : (TwoPowerCell.bot1 : TwoPowerCell m) < ν)
      (hmid : ∀ k' : Fin (m - 1), k0 ≤ k'.1 → TwoPowerCell.mid k' < ν)
      (j : ℕ) (hj : k0 ≤ j) (c0 : A) (hc0 : c0 ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Set A)) :
      y ^ j * c0 ∈ span K (bCell '' {i | i.1 < ν}) := by
    let L := span K (bCell '' {i | i.1 < ν})
    have hb_mem_L : ∀ κ : TwoPowerCell m, κ < ν → ∀ u v, bCell ⟨κ, u, v⟩ ∈ L :=
      fun κ hlt u v ↦ subset_span ⟨⟨κ, u, v⟩, hlt, rfl⟩
    by_cases hjm : m ≤ j
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjm
      rw [ht, pow_add, hy_pow_m, zero_mul, zero_mul]; exact zero_mem _
    · by_cases hjm1 : j = m - 1
      · subst hjm1
        have hbot0_mem : y ^ (m - 1) * c₀₁ ∈ L := by
          rw [← show bCell ⟨.bot0, (), ()⟩ = y ^ (m - 1) * c₀₁ from hb_apply _]
          exact hb_mem_L .bot0 hbot0 () ()
        have hbot1_mem : y ^ (m - 1) * c₁₁ ∈ L := by
          rw [← show bCell ⟨.bot1, (), ()⟩ = y ^ (m - 1) * c₁₁ from hb_apply _]
          exact hb_mem_L .bot1 hbot1 () ()
        rcases hc0 with rfl | rfl | rfl | rfl
        · rw [hc₀₀_eq, mul_add, ← mul_assoc, hy_pow_comm (m - 1) x, mul_assoc, ← pow_succ,
            Nat.sub_add_cancel hm_ge1, hy_pow_m, mul_zero, zero_add,
            ← mul_assoc, hy_pow_comm (m - 1) (x ^ 2), mul_assoc, sq, hx_sq,
            mul_assoc r₁ y (y ^ (m - 1) * u₁), ← mul_assoc y (y ^ (m - 1)) u₁,
            ← pow_succ', Nat.sub_add_cancel hm_ge1, hy_pow_m, zero_mul, mul_zero]
          exact zero_mem _
        · exact hbot0_mem
        · rw [hc₁₀_eq, mul_add, ← pow_succ, Nat.sub_add_cancel hm_ge1, hy_pow_m, zero_add]
          exact hbot0_mem
        · exact hbot1_mem
      · have hj_lt : j < m - 1 := by omega
        have hmid_lt : TwoPowerCell.mid ⟨j, hj_lt⟩ < ν := hmid ⟨j, hj_lt⟩ hj
        rcases hc0 with rfl | rfl | rfl | rfl
        · rw [← show bCell ⟨.mid ⟨j, hj_lt⟩, 0, 0⟩ = y ^ j * c₀₀ from hb_apply _]
          exact hb_mem_L (.mid ⟨j, hj_lt⟩) hmid_lt 0 0
        · rw [← show bCell ⟨.mid ⟨j, hj_lt⟩, 0, 1⟩ = y ^ j * c₀₁ from hb_apply _]
          exact hb_mem_L (.mid ⟨j, hj_lt⟩) hmid_lt 0 1
        · rw [← show bCell ⟨.mid ⟨j, hj_lt⟩, 1, 0⟩ = y ^ j * c₁₀ from hb_apply _]
          exact hb_mem_L (.mid ⟨j, hj_lt⟩) hmid_lt 1 0
        · rw [← show bCell ⟨.mid ⟨j, hj_lt⟩, 1, 1⟩ = y ^ j * c₁₁ from hb_apply _]
          exact hb_mem_L (.mid ⟨j, hj_lt⟩) hmid_lt 1 1
  have hx_all (ν : TwoPowerCell m) (s : TwoPowerFiber ν) :
      ∃ r : TwoPowerFiber ν → K, ∀ t : TwoPowerFiber ν,
        x * bCell ⟨ν, s, t⟩ - ∑ u : TwoPowerFiber ν, r u • bCell ⟨ν, u, t⟩ ∈
          span K (bCell '' {i | i.1 < ν}) := by
    cases ν with
    | bot0 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      rw [← mul_assoc, (hy_pow_comm (m - 1) x).symm, mul_assoc, hx_c01, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hm_ge1, hy_pow_m, zero_mul]
      exact zero_mem _
    | bot1 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      rw [← mul_assoc, (hy_pow_comm (m - 1) x).symm, mul_assoc, hx_c11,
        ← show bCell ⟨.bot0, (), ()⟩ = y ^ (m - 1) * c₀₁ from hb_apply _]
      exact subset_span ⟨⟨.bot0, (), ()⟩, by
        change twoPowerRank m .bot0 < twoPowerRank m .bot1; simp [twoPowerRank], rfl⟩
    | top1 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      have hmid0 := hy_c_in_L_of .top1 0
        (by change twoPowerRank m .bot0 < twoPowerRank m .top1; simp [twoPowerRank])
        (by change twoPowerRank m .bot1 < twoPowerRank m .top1; simp only [twoPowerRank]; omega)
        (fun k' _ ↦ by change m - k'.1 < m + 1; omega)
      have h00 := hmid0 0 le_rfl c₀₀ (by simp)
      have h10 := hmid0 0 le_rfl c₁₀ (by simp)
      rw [pow_zero, one_mul] at h00 h10
      rw [hx_u₀]
      exact add_mem h00 h10
    | top0 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      have htop1 : (TwoPowerCell.top1 : TwoPowerCell m) < .top0 := by
        change twoPowerRank m .top1 < twoPowerRank m .top0; simp [twoPowerRank]
      have hmid0 := hy_c_in_L_of .top0 0
        (by change twoPowerRank m .bot0 < twoPowerRank m .top0; simp [twoPowerRank])
        (by change twoPowerRank m .bot1 < twoPowerRank m .top0; simp [twoPowerRank])
        (fun k' _ ↦ by change m - k'.1 < m + 2; omega)
      have h11 := hmid0 0 le_rfl c₁₁ (by simp)
      have h01 := hmid0 0 le_rfl c₀₁ (by simp)
      rw [pow_zero, one_mul] at h11 h01
      rw [hx_1, ← show bCell ⟨.top1, (), ()⟩ = u₀ from hb_apply _]
      exact add_mem (add_mem (subset_span ⟨⟨.top1, (), ()⟩, htop1, rfl⟩) h11) h01
    | mid k =>
      have hge := hy_c_in_L_of (.mid k) (k.1 + 1)
        (by change 0 < m - k.1; omega)
        (by change 1 < m - k.1; omega)
        (fun k' hk' ↦ by change m - k'.1 < m - k.1; omega)
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · refine ⟨0, fun t ↦ ?_⟩
        rcases fin2_eq_zero_or_one t with rfl | rfl <;>
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 x).symm, mul_assoc, hx_c00, ← mul_assoc,
            ← pow_succ, mul_add]
          exact add_mem (hge _ le_rfl c₁₀ (by simp)) (hge _ le_rfl c₀₀ (by simp))
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 x).symm, mul_assoc, hx_c01, ← mul_assoc,
            ← pow_succ, mul_add]
          exact add_mem (hge _ le_rfl c₁₁ (by simp)) (hge _ le_rfl c₀₁ (by simp))
      · refine ⟨fun u ↦ if u = 0 then 1 else 0, fun t ↦ ?_⟩
        rcases fin2_eq_zero_or_one t with rfl | rfl
        · rw [Fin.sum_univ_two]
          simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_smul,
            zero_smul, add_zero]
          rw [hb_apply, hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 x).symm, mul_assoc, hx_c10, sub_self]
          exact zero_mem _
        · rw [Fin.sum_univ_two]
          simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_smul,
            zero_smul, add_zero]
          rw [hb_apply, hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 x).symm, mul_assoc, hx_c11, sub_self]
          exact zero_mem _
  have hu₁_all (ν : TwoPowerCell m) (s : TwoPowerFiber ν) :
      ∃ r : TwoPowerFiber ν → K, ∀ t : TwoPowerFiber ν,
        u₁ * bCell ⟨ν, s, t⟩ - ∑ u : TwoPowerFiber ν, r u • bCell ⟨ν, u, t⟩ ∈
          span K (bCell '' {i | i.1 < ν}) := by
    cases ν with
    | bot0 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      rw [← mul_assoc, (hy_pow_comm (m - 1) u₁).symm, mul_assoc, hu₁_c01, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hm_ge1, hy_pow_m, zero_mul]
      exact zero_mem _
    | bot1 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      rw [← mul_assoc, (hy_pow_comm (m - 1) u₁).symm, mul_assoc, hu₁_c11, mul_zero]
      exact zero_mem _
    | top1 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      have hmid0 := hy_c_in_L_of .top1 0
        (by change twoPowerRank m .bot0 < twoPowerRank m .top1; simp [twoPowerRank])
        (by change twoPowerRank m .bot1 < twoPowerRank m .top1; simp only [twoPowerRank]; omega)
        (fun k' _ ↦ by change m - k'.1 < m + 1; omega)
      have h10 := hmid0 0 le_rfl c₁₀ (by simp)
      rw [pow_zero, one_mul] at h10
      rw [hu₁_u₀]
      exact h10
    | top0 =>
      cases s
      refine ⟨0, fun t ↦ ?_⟩
      cases t
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [hb_apply]; dsimp only [bFun]
      have hmid0 := hy_c_in_L_of .top0 0
        (by change twoPowerRank m .bot0 < twoPowerRank m .top0; simp [twoPowerRank])
        (by change twoPowerRank m .bot1 < twoPowerRank m .top0; simp [twoPowerRank])
        (fun k' _ ↦ by change m - k'.1 < m + 2; omega)
      have h11 := hmid0 0 le_rfl c₁₁ (by simp)
      rw [pow_zero, one_mul] at h11
      rw [mul_one]
      exact h11
    | mid k =>
      have hge := hy_c_in_L_of (.mid k) (k.1 + 1)
        (by change 0 < m - k.1; omega)
        (by change 1 < m - k.1; omega)
        (fun k' hk' ↦ by change m - k'.1 < m - k.1; omega)
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · refine ⟨0, fun t ↦ ?_⟩
        rcases fin2_eq_zero_or_one t with rfl | rfl <;>
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 u₁).symm, mul_assoc, hu₁_c00, ← mul_assoc, ← pow_succ]
          exact hge _ le_rfl c₁₀ (by simp)
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 u₁).symm, mul_assoc, hu₁_c01, ← mul_assoc, ← pow_succ]
          exact hge _ le_rfl c₁₁ (by simp)
      · refine ⟨0, fun t ↦ ?_⟩
        rcases fin2_eq_zero_or_one t with rfl | rfl <;>
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 u₁).symm, mul_assoc, hu₁_c10, mul_zero]
          exact zero_mem _
        · rw [hb_apply]; dsimp only [bFun]
          rw [← mul_assoc, (hy_pow_comm k.1 u₁).symm, mul_assoc, hu₁_c11, mul_zero]
          exact zero_mem _
  let bCellCB : CellularBasis K A TwoPowerFiber :=
    { basis := bCell
      antiInvolution := PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup d)
      unop_antiInvolution_basis := fun μ s t ↦ by
        cases μ with
        | bot0 =>
          cases s; cases t
          simp only [hb_apply, bFun]
          rw [map_mul, MulOpposite.unop_mul, hinv_c01, hinv_y_pow, ← hy_pow_comm]
          have hdiff : y ^ (m - 1) * c₁₀ - y ^ (m - 1) * c₀₁ = 0 := by
            rw [hc₁₀_eq, mul_add, ← pow_succ, Nat.sub_add_cancel hm_ge1, hy_pow_m, zero_add]
            exact sub_self _
          exact sub_eq_zero.mp hdiff
        | bot1 =>
          cases s; cases t
          simp only [hb_apply, bFun]
          rw [map_mul, MulOpposite.unop_mul, hinv_c11, hinv_y_pow, ← hy_pow_comm]
        | top1 =>
          cases s; cases t
          simp only [hb_apply, bFun]; exact hinv_u₀
        | top0 =>
          cases s; cases t
          simp only [hb_apply, bFun]; simp
        | mid k =>
          rcases fin2_eq_zero_or_one s with rfl | rfl <;>
            rcases fin2_eq_zero_or_one t with rfl | rfl <;>
            simp only [hb_apply, bFun, map_mul, MulOpposite.unop_mul, hinv_y_pow, hinv_c00,
              hinv_c01, hinv_c10, hinv_c11, ← hy_pow_comm]
      exists_mul_basis := fun a μ s ↦ by
        have htop_adjoin : Algebra.adjoin K ({x, u₁} : Set A) = ⊤ := by
          rw [eq_top_iff, ← adjoin_sr_r_eq_top K d]
          refine Algebra.adjoin_le ?_
          have hx_in : x ∈ Algebra.adjoin K ({x, u₁} : Set A) := Algebra.subset_adjoin (by simp)
          have hu₁_in : u₁ ∈ Algebra.adjoin K ({x, u₁} : Set A) := Algebra.subset_adjoin (by simp)
          have hr₁_in : r₁ ∈ Algebra.adjoin K ({x, u₁} : Set A) := by
            rw [hr₁_x]; exact add_mem (one_mem _) hx_in
          have hs₁_in : s₁ ∈ Algebra.adjoin K ({x, u₁} : Set A) := by
            have hs₁_eq : s₁ = 1 + u₁ := by
              dsimp only [u₁]
              rw [← add_assoc, hadd_self 1, zero_add]
            rw [hs₁_eq]
            exact add_mem (one_mem _) hu₁_in
          rintro g (hg | hg)
          · rw [hg]
            change s₀ ∈ Algebra.adjoin K ({x, u₁} : Set A)
            rw [← hr₁_s₁]; exact mul_mem hr₁_in hs₁_in
          · rw [hg]; exact hr₁_in
        have ha_mem : a ∈ cellularMulSubalgebra bCell μ := by
          have ha_top : a ∈ (⊤ : Subalgebra K A) := trivial
          rw [← htop_adjoin] at ha_top
          refine Algebra.adjoin_le ?_ ha_top
          rintro g (rfl | rfl)
          · exact mem_cellularMulSubalgebra_of_forall bCell hx_all μ
          · exact mem_cellularMulSubalgebra_of_forall bCell hu₁_all μ
        exact exists_mul_basis_of_mem_cellularMulSubalgebra ha_mem s }
  exact IsCellularWith.of_cellularBasis bCellCB

/-- Over any field `K` of characteristic `2` and any exponent `a : ℕ`,
`MonoidAlgebra K (DihedralGroup (2 ^ a))` is cellular with respect to group inversion. -/
theorem isCellularWith_of_twoPower {K : Type*} [Field K] [CharP K 2] (a : ℕ) :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (2 ^ a))) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [pow_zero]
    exact isCellularWith_of_isPrimitiveRoot 1 (by simp) IsPrimitiveRoot.one
  · exact twoPower_pos_cellularWith a (Nat.one_le_iff_ne_zero.mpr ha0)

/-- Over any field `K` of prime characteristic `p` and any exponent `a : ℕ`,
`MonoidAlgebra K (DihedralGroup (p ^ a))` is cellular with respect to group inversion. -/
theorem isCellularWith_of_primePower {K : Type*} [Field K] (p a : ℕ) [hp : Fact p.Prime]
    [CharP K p] :
    IsCellularWith K (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup (p ^ a))) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact isCellularWith_of_twoPower a
  · rcases eq_or_ne a 0 with rfl | ha0
    · rw [pow_zero]
      exact isCellularWith_of_isPrimitiveRoot 1 (by simp) IsPrimitiveRoot.one
    · have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
      exact isCellularWith_of_oddPrimePower p a (Nat.pos_of_ne_zero ha0) (hp_odd.pow)

end DihedralGroup
