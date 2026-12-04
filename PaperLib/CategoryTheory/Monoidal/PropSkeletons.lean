module

public import PaperLib.CategoryTheory.Monoidal.PropCategory
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Block Permutations and Lafont's Skeleton PROPs

This module formalizes block-swapping permutations, parallel products of permutations,
the compatibility of `CategoryTheory.PropObj.ofPerm` with block swaps, and Yves Lafont's
six canonical concrete skeleton PROPs on finite ordinals `Fin n`.

## Main definitions

* `CategoryTheory.PropObj.blockSwapEquiv`, `CategoryTheory.PropObj.blockSwapPerm`,
  `CategoryTheory.PropObj.permTensor`: block-swapping bijections/permutations and parallel
  (block-diagonal) permutation products.
* `CategoryTheory.PropObj.ofPerm_tensor` and `CategoryTheory.PropObj.ofPerm_blockSwap`:
  evaluation of the canonical symmetric group action `ofPerm` on parallel products and
  block swaps.
* `CategoryTheory.PropObj.funSkel`: the PROP of all functions `Fin m → Fin n`.
* `CategoryTheory.PropObj.bijSkel`: the PROP of bijections `Fin m ≃ Fin n`.
* `CategoryTheory.PropObj.injSkel`: the PROP of injective functions
  `{f : Fin m → Fin n // Function.Injective f}`.
* `CategoryTheory.PropObj.surjSkel`: the PROP of surjective functions
  `{f : Fin m → Fin n // Function.Surjective f}`.
* `CategoryTheory.PropObj.pfunSkel`: the PROP of partial functions `Fin m → Option (Fin n)`.
* `CategoryTheory.PropObj.relSkel`: the PROP of binary relations `Fin m → Fin n → Prop`.
-/

universe v

namespace CategoryTheory

@[expose] public section

namespace PropObj

private theorem adjSym_eq_tensor_three (S : PropObj.{v}) {n a c : ℕ} (i : Fin (n - 1))
    (ha : a = i.val) (hc : c = n - 2 - i.val) :
    S.adjSym i = castMor (by omega) (by omega)
      (S.tensor (S.tensor (S.id a) (S.sym 1 1)) (S.id c)) := by
  subst ha; subst hc; rw [adjSym_def]

/-! ### Block permutations, parallel permutation product, and `ofPerm_blockSwap` -/

/-- The block-swapping bijection `Fin (m + n) ≃ Fin (n + m)`. -/
def blockSwapEquiv (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv)

theorem blockSwapEquiv_def (m n : ℕ) :
    blockSwapEquiv m n =
      finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv) :=
  rfl

@[simp]
theorem blockSwapEquiv_val (m n : ℕ) (x : Fin (m + n)) :
    ((blockSwapEquiv m n x : Fin (n + m)) : ℕ) =
      if (x : ℕ) < m then (x : ℕ) + n else (x : ℕ) - m := by
  rw [blockSwapEquiv_def]
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  cases y with
  | inl i =>
    have hlt : (i : ℕ) < m := i.isLt
    simp [hlt]; omega
  | inr j =>
    have hnot : ¬ (m + (j : ℕ) < m) := by omega
    simp [hnot]

@[simp]
theorem blockSwapEquiv_castAdd (m n : ℕ) (i : Fin m) :
    blockSwapEquiv m n (Fin.castAdd n i) = Fin.natAdd n i := by
  ext; simp [Nat.add_comm]

@[simp]
theorem blockSwapEquiv_natAdd (m n : ℕ) (j : Fin n) :
    blockSwapEquiv m n (Fin.natAdd m j) = Fin.castAdd m j := by
  ext; simp

/-- The block-swapping permutation `Equiv.Perm (Fin (m + n))` sending `i < m` to `i + n`
and `m + j` to `j`. -/
def blockSwapPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  (blockSwapEquiv m n).trans (finCongr (Nat.add_comm n m))

theorem blockSwapPerm_def (m n : ℕ) :
    blockSwapPerm m n = (blockSwapEquiv m n).trans (finCongr (Nat.add_comm n m)) :=
  rfl

@[simp]
theorem blockSwapPerm_val (m n : ℕ) (x : Fin (m + n)) :
    ((blockSwapPerm m n x : Fin (m + n)) : ℕ) =
      if (x : ℕ) < m then (x : ℕ) + n else (x : ℕ) - m := by
  simp [blockSwapPerm_def]

/-- Parallel (block-diagonal) product of two permutations. -/
def permTensor {m n : ℕ} (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

theorem permTensor_def {m n : ℕ} (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n)) :
    permTensor e₁ e₂ = finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv) :=
  rfl

@[simp]
theorem permTensor_one_one (m n : ℕ) :
    permTensor (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  cases y <;> simp [permTensor_def]

theorem permTensor_mul {m n : ℕ} (e₁ e₁' : Equiv.Perm (Fin m))
    (e₂ e₂' : Equiv.Perm (Fin n)) :
    permTensor (e₁ * e₁') (e₂ * e₂') = permTensor e₁ e₂ * permTensor e₁' e₂' := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  cases y <;> simp [permTensor_def, Equiv.Perm.mul_apply]

private theorem permTensor_val {m n : ℕ} (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n))
    (x : Fin (m + n)) :
    ((permTensor e₁ e₂ x : Fin (m + n)) : ℕ) =
      if h : (x : ℕ) < m then (e₁ ⟨x.val, h⟩ : ℕ)
      else m + (e₂ ⟨x.val - m, by omega⟩ : ℕ) := by
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  cases y with
  | inl i => simp [permTensor_def, i.isLt]
  | inr j =>
    have hnot : ¬ (m + (j : ℕ) < m) := by omega
    simp [permTensor_def, hnot]

private theorem castMor_tensor_left (S : PropObj.{v}) {m₁ m₁' n₁ n₁' m₂ n₂ : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (f : S.Hom m₁ n₁) (g : S.Hom m₂ n₂) :
    S.tensor (castMor hm₁ hn₁ f) g =
      castMor (congrArg (· + m₂) hm₁) (congrArg (· + n₂) hn₁) (S.tensor f g) := by
  subst hm₁; subst hn₁; rfl

private theorem castMor_tensor_right (S : PropObj.{v}) {m₁ n₁ m₂ m₂' n₂ n₂' : ℕ}
    (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂') (f : S.Hom m₁ n₁) (g : S.Hom m₂ n₂) :
    S.tensor f (castMor hm₂ hn₂ g) =
      castMor (congrArg (m₁ + ·) hm₂) (congrArg (n₁ + ·) hn₂) (S.tensor f g) := by
  subst hm₂; subst hn₂; rfl

private theorem tensor_adjSym_right (S : PropObj.{v}) {m : ℕ} (n : ℕ) (i : Fin (m - 1)) :
    S.tensor (S.adjSym i) (S.id n) = S.adjSym (n := m + n) ⟨i.val, by omega⟩ := by
  have hi : i.val < m + n - 1 := by omega
  have h1 : m - 2 - i.val + n = m + n - 2 - (i : ℕ) := by omega
  rw [S.adjSym_eq_tensor_three (n := m + n) ⟨i.val, hi⟩ (a := i.val)
    (c := m - 2 - i.val + n) rfl h1, S.adjSym_def i]
  rw [castMor_tensor_left,
    (castMor_eq_iff (Nat.add_assoc (i.val + (1 + 1)) (m - 2 - i.val) n)
      (Nat.add_assoc (i.val + (1 + 1)) (m - 2 - i.val) n) _ _).mp (S.tensor_assoc _ _ _),
    S.tensor_id, castMor_castMor]

private theorem tensor_adjSym_left (S : PropObj.{v}) (m : ℕ) {n : ℕ} (j : Fin (n - 1)) :
    S.tensor (S.id m) (S.adjSym j) = S.adjSym (n := m + n) ⟨m + j.val, by omega⟩ := by
  have hj : m + j.val < m + n - 1 := by omega
  have h1 : n - 2 - j.val = m + n - 2 - (m + j.val) := by omega
  rw [S.adjSym_eq_tensor_three (n := m + n) ⟨m + j.val, hj⟩ (a := m + j.val)
    (c := n - 2 - j.val) rfl h1, S.adjSym_def j]
  rw [castMor_tensor_right, ← S.tensor_assoc, ← S.tensor_assoc, S.tensor_id, castMor_castMor]
  rfl

/-- `ofPerm` is compatible with the parallel product of permutations. -/
theorem ofPerm_tensor (S : PropObj.{v}) {m n : ℕ}
    (e₁ : Equiv.Perm (Fin m)) (e₂ : Equiv.Perm (Fin n)) :
    S.ofPerm (permTensor e₁ e₂) = S.tensor (S.ofPerm e₁) (S.ofPerm e₂) := by
  have hleft : ∀ e : Equiv.Perm (Fin m),
      S.ofPerm (permTensor e (1 : Equiv.Perm (Fin n))) = S.tensor (S.ofPerm e) (S.id n) := by
    let φ₁ : Equiv.Perm (Fin m) →* EndComp S (m + n) :=
      (S.ofPermHom (m + n)).comp
        { toFun := fun e => permTensor e 1
          map_one' := permTensor_one_one m n
          map_mul' := fun a b => by rw [← permTensor_mul, mul_one] }
    let φ₂ : Equiv.Perm (Fin m) →* EndComp S (m + n) :=
      { toFun := fun e => ⟨S.tensor (S.ofPerm e) (S.id n)⟩
        map_one' := by apply EndComp.ext; simp
        map_mul' := fun a b => by
          apply EndComp.ext
          simp only [endComp_mul_val, ofPerm_mul, ← S.interchange, S.comp_id] }
    have heq : φ₁ = φ₂ := by
      apply (TauCeti.permCoxeterSystem m).ext_simple
      intro i
      apply EndComp.ext
      simp only [φ₁, φ₂, MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple]
      change S.ofPerm (permTensor (TauCeti.BraidGroup.transposition i) 1) =
        S.tensor (S.ofPerm (TauCeti.BraidGroup.transposition i)) (S.id n)
      have hi : i.val < m + n - 1 := by omega
      have hpt : permTensor (TauCeti.BraidGroup.transposition i) (1 : Equiv.Perm (Fin n)) =
          TauCeti.BraidGroup.transposition (n := m + n) ⟨i.val, hi⟩ := by
        ext x
        rw [permTensor_val, TauCeti.BraidGroup.val_transposition_apply]
        by_cases hx : (x : ℕ) < m
        · simp only [hx, ↓reduceDIte]
          rw [TauCeti.BraidGroup.val_transposition_apply]
        · simp only [hx, ↓reduceDIte, Equiv.Perm.one_apply]
          split_ifs <;> omega
      rw [hpt, S.ofPerm_transposition, S.ofPerm_transposition, S.tensor_adjSym_right]
    intro e
    exact congrArg (fun φ : Equiv.Perm (Fin m) →* EndComp S (m + n) => (φ e).val) heq
  have hright : ∀ e : Equiv.Perm (Fin n),
      S.ofPerm (permTensor (1 : Equiv.Perm (Fin m)) e) = S.tensor (S.id m) (S.ofPerm e) := by
    let ψ₁ : Equiv.Perm (Fin n) →* EndComp S (m + n) :=
      (S.ofPermHom (m + n)).comp
        { toFun := fun e => permTensor 1 e
          map_one' := permTensor_one_one m n
          map_mul' := fun a b => by rw [← permTensor_mul, mul_one] }
    let ψ₂ : Equiv.Perm (Fin n) →* EndComp S (m + n) :=
      { toFun := fun e => ⟨S.tensor (S.id m) (S.ofPerm e)⟩
        map_one' := by apply EndComp.ext; simp
        map_mul' := fun a b => by
          apply EndComp.ext
          simp only [endComp_mul_val, ofPerm_mul, ← S.interchange, S.comp_id] }
    have heq : ψ₁ = ψ₂ := by
      apply (TauCeti.permCoxeterSystem n).ext_simple
      intro j
      apply EndComp.ext
      simp only [ψ₁, ψ₂, MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple]
      change S.ofPerm (permTensor 1 (TauCeti.BraidGroup.transposition j)) =
        S.tensor (S.id m) (S.ofPerm (TauCeti.BraidGroup.transposition j))
      have hj : m + j.val < m + n - 1 := by omega
      have hpt : permTensor (1 : Equiv.Perm (Fin m)) (TauCeti.BraidGroup.transposition j) =
          TauCeti.BraidGroup.transposition (n := m + n) ⟨m + j.val, hj⟩ := by
        ext x
        rw [permTensor_val, TauCeti.BraidGroup.val_transposition_apply]
        by_cases hx : (x : ℕ) < m
        · simp only [hx, ↓reduceDIte, Equiv.Perm.one_apply]
          split_ifs <;> omega
        · simp only [hx, ↓reduceDIte]
          rw [TauCeti.BraidGroup.val_transposition_apply]
          have hsub : ((⟨(x : ℕ) - m, by omega⟩ : Fin n) : ℕ) = (x : ℕ) - m := rfl
          rw [hsub]
          split_ifs <;> omega
      rw [hpt, S.ofPerm_transposition, S.ofPerm_transposition, S.tensor_adjSym_left]
    intro e
    exact congrArg (fun φ : Equiv.Perm (Fin n) →* EndComp S (m + n) => (φ e).val) heq
  have hsplit : permTensor e₁ e₂ = permTensor 1 e₂ * permTensor e₁ 1 := by
    rw [← permTensor_mul, one_mul, mul_one]
  rw [hsplit, S.ofPerm_mul, hleft, hright, ← S.interchange, S.comp_id, S.id_comp]

private def castPerm {m n : ℕ} (h : m = n) (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  (finCongr h).symm.trans (e.trans (finCongr h))

private theorem ofPerm_castPerm (S : PropObj.{v}) {m n : ℕ} (h : m = n)
    (e : Equiv.Perm (Fin m)) :
    S.ofPerm (castPerm h e) = castMor h h (S.ofPerm e) := by
  subst h; simp [castPerm]

private theorem ofPerm_blockSwap_one (S : PropObj.{v}) (m : ℕ) :
    S.ofPerm (blockSwapPerm m 1) = castMor rfl (Nat.add_comm 1 m) (S.sym m 1) := by
  induction m with
  | zero =>
    have h1 : blockSwapPerm 0 1 = 1 := by ext x; simp
    rw [h1, S.ofPerm_one]
    exact (S.sym_zero_left 1).symm
  | succ m ih =>
    have hfact : blockSwapPerm (m + 1) 1 =
        permTensor (blockSwapPerm m 1) (1 : Equiv.Perm (Fin 1)) *
        castPerm (Nat.add_assoc m 1 1).symm
          (permTensor (1 : Equiv.Perm (Fin m)) (blockSwapPerm 1 1)) := by
      ext x
      rw [Equiv.Perm.mul_apply]
      dsimp only [castPerm, Equiv.trans_apply, Equiv.symm_symm]
      set y : Fin (m + (1 + 1)) := finCongr (Nat.add_assoc m 1 1) x
      have hy : (y : ℕ) = (x : ℕ) := by simp [y]
      set z : Fin ((m + 1) + 1) :=
        (finCongr (Nat.add_assoc m 1 1)).symm
          (permTensor (1 : Equiv.Perm (Fin m)) (blockSwapPerm 1 1) y)
      change ((blockSwapPerm (m + 1) 1 x : Fin ((m + 1) + 1)) : ℕ) =
        ((permTensor (blockSwapPerm m 1) (1 : Equiv.Perm (Fin 1)) z : Fin ((m + 1) + 1)) : ℕ)
      by_cases h1 : (x : ℕ) < m
      · have h1m : (x : ℕ) < m + 1 := by omega
        have h1a : (y : ℕ) < m := by omega
        have hv : ((permTensor (1 : Equiv.Perm (Fin m)) (blockSwapPerm 1 1) y :
            Fin (m + (1 + 1))) : ℕ) = x := by
          rw [permTensor_val, dite_eq_left h1a]; simp [hy]
        have hz : (z : ℕ) = x := by simp [z, hv]
        have hzm : (z : ℕ) < m + 1 := by omega
        rw [blockSwapPerm_val, ite_eq_left h1m, permTensor_val, dite_eq_left hzm,
          blockSwapPerm_val]
        have hzm' : (⟨(z : ℕ), hzm⟩ : Fin (m + 1)).val < m := by simp [hz, h1]
        rw [ite_eq_left hzm']
        simp [hz]
      · by_cases h2 : (x : ℕ) < m + 1
        · have h2a : ¬ (y : ℕ) < m := by omega
          have hv : ((permTensor (1 : Equiv.Perm (Fin m)) (blockSwapPerm 1 1) y :
              Fin (m + (1 + 1))) : ℕ) = m + 1 := by
            rw [permTensor_val, dite_eq_right h2a, blockSwapPerm_val]
            have hy0 : (⟨(y : ℕ) - m, by omega⟩ : Fin (1 + 1)).val < 1 := by simp [hy]; omega
            rw [ite_eq_left hy0]
            simp [hy]; omega
          have hzm : ¬ (z : ℕ) < m + 1 := by simp [z, hv]
          rw [blockSwapPerm_val, ite_eq_left h2, permTensor_val, dite_eq_right hzm]
          simp [z, hv]; omega
        · have h3a : ¬ (y : ℕ) < m := by omega
          have hv : ((permTensor (1 : Equiv.Perm (Fin m)) (blockSwapPerm 1 1) y :
              Fin (m + (1 + 1))) : ℕ) = m := by
            rw [permTensor_val, dite_eq_right h3a, blockSwapPerm_val]
            have hy1 : ¬ (⟨(y : ℕ) - m, by omega⟩ : Fin (1 + 1)).val < 1 := by
              simp [hy]; omega
            rw [ite_eq_right hy1]
            simp [hy]; omega
          have hzm : (z : ℕ) < m + 1 := by simp [z, hv]
          have hzm' : ¬ (⟨(z : ℕ), hzm⟩ : Fin (m + 1)).val < m := by simp [z, hv]
          rw [blockSwapPerm_val, ite_eq_right h2, permTensor_val, dite_eq_left hzm,
            blockSwapPerm_val, ite_eq_right hzm']
          simp [z, hv]; omega
    have h11 : S.ofPerm (blockSwapPerm 1 1) = S.sym 1 1 := by
      have ht : blockSwapPerm 1 1 = TauCeti.BraidGroup.transposition (n := 2) ⟨0, by omega⟩ := by
        ext x
        rw [blockSwapPerm_val, TauCeti.BraidGroup.val_transposition_apply]
        split_ifs <;> omega
      rw [ht, S.ofPerm_transposition]
      have hadj : S.adjSym (n := 2) ⟨0, by omega⟩ =
          castMor (rfl : 0 + (1 + 1) + 0 = 2) (rfl : 0 + (1 + 1) + 0 = 2)
            (S.tensor (S.tensor (S.id 0) (S.sym 1 1)) (S.id 0)) := by
        rw [S.adjSym_def]; rfl
      rw [hadj, S.tensor_zero_right,
        (castMor_eq_iff (Nat.zero_add (1 + 1)) (Nat.zero_add (1 + 1)) _ _).mp
          (S.tensor_zero_left (S.sym 1 1)),
        castMor_castMor, castMor_rfl]
    rw [hfact, S.ofPerm_mul, S.ofPerm_castPerm, S.ofPerm_tensor, S.ofPerm_tensor,
      S.ofPerm_one, S.ofPerm_one, h11, ih, castMor_tensor_left, comp_castMor_right]
    have hmid :
        S.comp (castMor (Nat.add_assoc m 1 1).symm (Nat.add_assoc m 1 1).symm
            (S.tensor (S.id m) (S.sym 1 1)))
          (S.tensor (S.sym m 1) (S.id 1)) =
        castMor rfl (Nat.add_assoc 1 m 1).symm (S.sym (m + 1) 1) :=
      S.sym_add_left m 1 1
    rw [hmid, castMor_castMor]

/-- Evaluating `ofPerm` on the block-swap permutation recovers `S.sym m n`. -/
theorem ofPerm_blockSwap (S : PropObj.{v}) (m n : ℕ) :
    S.ofPerm (blockSwapPerm m n) = castMor rfl (Nat.add_comm n m) (S.sym m n) := by
  induction n with
  | zero =>
    have h1 : blockSwapPerm m 0 = 1 := by
      ext x
      have hx : (x : ℕ) < m := x.isLt
      rw [blockSwapPerm_val]; simp [hx]
    rw [h1, S.ofPerm_one]
    exact (S.sym_zero_right m).symm
  | succ n ih =>
    have hnm : n + (m + 1) = m + (n + 1) := by omega
    have hfact : blockSwapPerm m (n + 1) =
        castPerm hnm (permTensor (1 : Equiv.Perm (Fin n)) (blockSwapPerm m 1)) *
        castPerm (Nat.add_assoc m n 1)
          (permTensor (blockSwapPerm m n) (1 : Equiv.Perm (Fin 1))) := by
      ext x
      rw [Equiv.Perm.mul_apply]
      dsimp only [castPerm, Equiv.trans_apply, Equiv.symm_symm]
      set y : Fin ((m + n) + 1) := finCongr (Nat.add_assoc m n 1).symm x
      have hy : (y : ℕ) = (x : ℕ) := by simp [y]
      set z : Fin (n + (m + 1)) :=
        (finCongr hnm).symm (permTensor (blockSwapPerm m n) (1 : Equiv.Perm (Fin 1)) y)
      change ((blockSwapPerm m (n + 1) x : Fin (m + (n + 1))) : ℕ) =
        ((finCongr hnm (permTensor (1 : Equiv.Perm (Fin n)) (blockSwapPerm m 1) z) :
          Fin (m + (n + 1))) : ℕ)
      have hz_val : (z : ℕ) =
          ((permTensor (blockSwapPerm m n) (1 : Equiv.Perm (Fin 1)) y :
            Fin ((m + n) + 1)) : ℕ) := by
        simp [z]
      by_cases h1 : (x : ℕ) < m
      · have ha : (y : ℕ) < m + n := by omega
        have hz : (z : ℕ) = x + n := by
          rw [hz_val, permTensor_val, dite_eq_left ha, blockSwapPerm_val]
          have hy1 : (⟨(y : ℕ), ha⟩ : Fin (m + n)).val < m := by simp [hy, h1]
          rw [ite_eq_left hy1]
          simp [hy]
        have hzn : ¬ (z : ℕ) < n := by omega
        have hzm : (⟨(z : ℕ) - n, by omega⟩ : Fin (m + 1)).val < m := by simp [hz, h1]
        rw [blockSwapPerm_val, ite_eq_left h1, finCongr_apply, Fin.val_cast,
          permTensor_val, dite_eq_right hzn, blockSwapPerm_val, ite_eq_left hzm]
        simp [hz]; omega
      · by_cases h2 : (x : ℕ) < m + n
        · have ha : (y : ℕ) < m + n := by omega
          have hz : (z : ℕ) = x - m := by
            rw [hz_val, permTensor_val, dite_eq_left ha, blockSwapPerm_val]
            have hy1 : ¬ (⟨(y : ℕ), ha⟩ : Fin (m + n)).val < m := by simp [hy, h1]
            rw [ite_eq_right hy1]
            simp [hy]
          have hzn : (z : ℕ) < n := by omega
          rw [blockSwapPerm_val, ite_eq_right h1, finCongr_apply, Fin.val_cast,
            permTensor_val, dite_eq_left hzn]
          simp [hz]
        · have ha : ¬ (y : ℕ) < m + n := by omega
          have hz : (z : ℕ) = m + n := by
            rw [hz_val, permTensor_val, dite_eq_right ha]
            simp [hy]
          have hzn : ¬ (z : ℕ) < n := by omega
          have hzm : ¬ (⟨(z : ℕ) - n, by omega⟩ : Fin (m + 1)).val < m := by simp [hz]
          rw [blockSwapPerm_val, ite_eq_right h1, finCongr_apply, Fin.val_cast,
            permTensor_val, dite_eq_right hzn, blockSwapPerm_val, ite_eq_right hzm]
          simp [hz]; omega
    rw [hfact, S.ofPerm_mul, S.ofPerm_castPerm, S.ofPerm_castPerm, S.ofPerm_tensor,
      S.ofPerm_tensor, S.ofPerm_one, S.ofPerm_one, ih, S.ofPerm_blockSwap_one,
      castMor_tensor_left, castMor_tensor_right, castMor_castMor, castMor_castMor]
    have h22 : (n + m) + 1 = n + (1 + m) := by omega
    have h23 : n + (1 + m) = m + (n + 1) := by omega
    have hmid :
        S.comp (castMor (Nat.add_assoc m n 1) (h22.trans h23)
            (S.tensor (S.sym m n) (S.id 1)))
          (castMor hnm (by omega) (S.tensor (S.id n) (S.sym m 1))) =
        castMor rfl (by omega)
          (S.comp (castMor (Nat.add_assoc m n 1) (Nat.add_assoc n m 1)
              (S.tensor (S.sym m n) (S.id 1)))
            (S.tensor (S.id n) (S.sym m 1))) := by
      have h1 := S.castMor_comp (rfl : m + (n + 1) = m + (n + 1)) hnm
        (show n + (1 + m) = m + (n + 1) by omega)
        (castMor (Nat.add_assoc m n 1) (Nat.add_assoc n m 1)
          (S.tensor (S.sym m n) (S.id 1)))
        (S.tensor (S.id n) (S.sym m 1))
      simp only [castMor_castMor] at h1 ⊢
      exact h1
    rw [hmid, S.sym_add_right m n 1, castMor_castMor]

/-- Square block-swap evaluation without arity cast. -/
theorem ofPerm_blockSwap_self (S : PropObj.{v}) (m : ℕ) :
    S.ofPerm (blockSwapPerm m m) = S.sym m m := by
  simpa using S.ofPerm_blockSwap m m

/-! ### Lafont's six canonical concrete PROPs -/

private theorem finCongr_add_assoc_castAdd_castAdd (m₁ m₂ m₃ : ℕ) (i : Fin m₁) :
    finCongr (Nat.add_assoc m₁ m₂ m₃).symm (Fin.castAdd (m₂ + m₃) i) =
      Fin.castAdd m₃ (Fin.castAdd m₂ i) := by
  ext; simp

private theorem finCongr_add_assoc_natAdd_castAdd (m₁ m₂ m₃ : ℕ) (j : Fin m₂) :
    finCongr (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.castAdd m₃ j)) =
      Fin.castAdd m₃ (Fin.natAdd m₁ j) := by
  ext; simp

private theorem finCongr_add_assoc_natAdd_natAdd (m₁ m₂ m₃ : ℕ) (k : Fin m₃) :
    finCongr (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.natAdd m₂ k)) =
      Fin.natAdd (m₁ + m₂) k := by
  ext; simp [Nat.add_assoc]

private theorem castMor_fun {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (f : Fin m → Fin n) (x : Fin m') :
    castMor (Hom := fun a b => Fin a → Fin b) hm hn f x = finCongr hn (f (finCongr hm.symm x)) := by
  subst hm; subst hn; rfl

/-- Parallel (coproduct) tensor of finite functions `Fin m → Fin n` and `Fin p → Fin q`. -/
def funTensor {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) :
    Fin (m + p) → Fin (n + q) :=
  finSumFinEquiv ∘ Sum.map f g ∘ finSumFinEquiv.symm

theorem funTensor_def {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) :
    funTensor f g = finSumFinEquiv ∘ Sum.map f g ∘ finSumFinEquiv.symm :=
  rfl

@[simp]
theorem funTensor_apply_left {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) (i : Fin m) :
    funTensor f g (Fin.castAdd p i) = Fin.castAdd q (f i) := by
  simp [funTensor]

@[simp]
theorem funTensor_apply_right {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) (j : Fin p) :
    funTensor f g (Fin.natAdd m j) = Fin.natAdd n (g j) := by
  simp [funTensor]

theorem funTensor_id (m n : ℕ) :
    funTensor (_root_.id : Fin m → Fin m) (_root_.id : Fin n → Fin n) = _root_.id := by
  funext x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x; cases y <;> simp [funTensor]

theorem funTensor_interchange {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (g₁ : Fin n₁ → Fin k₁)
    (f₂ : Fin m₂ → Fin n₂) (g₂ : Fin n₂ → Fin k₂) :
    funTensor (g₁ ∘ f₁) (g₂ ∘ f₂) = funTensor g₁ g₂ ∘ funTensor f₁ f₂ := by
  funext x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x; cases y <;> simp [funTensor]

theorem funTensor_zero_left {m n : ℕ} (f : Fin m → Fin n) :
    castMor (Hom := fun a b => Fin a → Fin b) (Nat.zero_add m) (Nat.zero_add n)
      (funTensor (_root_.id : Fin 0 → Fin 0) f) = f := by
  funext x
  rw [castMor_fun]
  have hx : finCongr (Nat.zero_add m).symm x = Fin.natAdd 0 x := by ext; simp
  rw [hx, funTensor_apply_right]
  ext; simp

theorem funTensor_zero_right {m n : ℕ} (f : Fin m → Fin n) :
    funTensor f (_root_.id : Fin 0 → Fin 0) = f := by
  funext x
  have hx : (x : Fin (m + 0)) = Fin.castAdd 0 x := by ext; simp
  rw [hx, funTensor_apply_left]
  ext; simp

theorem funTensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (f₃ : Fin m₃ → Fin n₃) :
    castMor (Hom := fun a b => Fin a → Fin b) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
      (funTensor (funTensor f₁ f₂) f₃) = funTensor f₁ (funTensor f₂ f₃) := by
  funext x
  rw [castMor_fun]
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
  cases a with
  | inl i =>
    rw [finSumFinEquiv_apply_left, finCongr_add_assoc_castAdd_castAdd, funTensor_apply_left,
      funTensor_apply_left, funTensor_apply_left]
    ext; simp
  | inr jk =>
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective jk
    cases b with
    | inl j =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        finCongr_add_assoc_natAdd_castAdd, funTensor_apply_left, funTensor_apply_right,
        funTensor_apply_right, funTensor_apply_left]
      ext; simp
    | inr k =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        finCongr_add_assoc_natAdd_natAdd, funTensor_apply_right, funTensor_apply_right,
        funTensor_apply_right]
      ext; simp [Nat.add_assoc]

theorem blockSwapEquiv_inv (m n : ℕ) :
    (blockSwapEquiv n m : Fin (n + m) → Fin (m + n)) ∘ blockSwapEquiv m n = _root_.id := by
  funext x; ext; simp only [Function.comp_apply, _root_.id_eq, blockSwapEquiv_val]
  split_ifs <;> omega

theorem blockSwapEquiv_nat {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) :
    (blockSwapEquiv n q : Fin (n + q) → Fin (q + n)) ∘ funTensor f g =
      funTensor g f ∘ blockSwapEquiv m p := by
  funext x; obtain ⟨y, rfl⟩ :=
    finSumFinEquiv.surjective x; cases y <;> simp [funTensor, blockSwapEquiv_def]

theorem blockSwapEquiv_zero_left (n : ℕ) :
    castMor (Hom :=
      fun a b => Fin a → Fin b) (Nat.zero_add n) rfl (blockSwapEquiv 0 n) = _root_.id := by
  funext x
  rw [castMor_fun]
  have hx : finCongr (Nat.zero_add n).symm x = Fin.natAdd 0 x := by ext; simp
  rw [hx, blockSwapEquiv_natAdd]
  ext; simp

theorem blockSwapEquiv_add_right (m n k : ℕ) :
    funTensor (_root_.id : Fin n → Fin n) (blockSwapEquiv m k) ∘
      castMor (Hom := fun a b => Fin a → Fin b) (Nat.add_assoc m n k) (Nat.add_assoc n m k)
        (funTensor (blockSwapEquiv m n) (_root_.id : Fin k → Fin k)) =
    castMor (Hom :=
      fun a b => Fin a → Fin b) rfl (Nat.add_assoc n k m) (blockSwapEquiv m (n + k)) := by
  funext x
  simp only [Function.comp_apply, castMor_fun]
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
  cases a with
  | inl i =>
    rw [finSumFinEquiv_apply_left, finCongr_add_assoc_castAdd_castAdd,
      funTensor_apply_left, blockSwapEquiv_castAdd]
    have h1 : finCongr (Nat.add_assoc n m k) (Fin.castAdd k (Fin.natAdd n i)) =
        Fin.natAdd n (Fin.castAdd k i) := by ext; simp
    rw [h1, funTensor_apply_right, blockSwapEquiv_castAdd]
    ext; simp; omega
  | inr jk =>
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective jk
    cases b with
    | inl j =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        finCongr_add_assoc_natAdd_castAdd, funTensor_apply_left, blockSwapEquiv_natAdd]
      have h1 : finCongr (Nat.add_assoc n m k) (Fin.castAdd k (Fin.castAdd m j)) =
          Fin.castAdd (m + k) j := by ext; simp
      rw [h1, funTensor_apply_left, _root_.id_eq, finCongr_refl, Equiv.refl_apply,
        blockSwapEquiv_natAdd]
      ext; simp
    | inr k' =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        finCongr_add_assoc_natAdd_natAdd, funTensor_apply_right, _root_.id_eq]
      have h1 : finCongr (Nat.add_assoc n m k) (Fin.natAdd (n + m) k') =
          Fin.natAdd n (Fin.natAdd m k') := by ext; simp [Nat.add_assoc]
      rw [h1, funTensor_apply_right, blockSwapEquiv_natAdd, finCongr_refl, Equiv.refl_apply,
        blockSwapEquiv_natAdd]
      ext; simp

/-- The PROP of all functions between finite ordinals (`Fin m → Fin n`). -/
def funSkel : PropObj.{0} where
  Hom m n := Fin m → Fin n
  id _ := _root_.id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensor f g := funTensor f g
  tensor_id m n := funTensor_id m n
  interchange f₁ g₁ f₂ g₂ := funTensor_interchange f₁ g₁ f₂ g₂
  tensor_zero_left f := funTensor_zero_left f
  tensor_zero_right f := funTensor_zero_right f
  tensor_assoc f₁ f₂ f₃ := funTensor_assoc f₁ f₂ f₃
  sym m n := blockSwapEquiv m n
  sym_inv m n := blockSwapEquiv_inv m n
  sym_nat f g := blockSwapEquiv_nat f g
  sym_zero_left n := blockSwapEquiv_zero_left n
  sym_add_right m n k := blockSwapEquiv_add_right m n k

@[simp]
theorem funSkel_hom_def (m n : ℕ) : funSkel.Hom m n = (Fin m → Fin n) :=
  rfl

@[simp]
theorem funSkel_id_apply (n : ℕ) (x : Fin n) : funSkel.id n x = x :=
  rfl

@[simp]
theorem funSkel_comp_apply {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) (x : Fin m) :
    funSkel.comp f g x = g (f x) :=
  rfl

@[simp]
theorem funSkel_tensor_apply {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q)
    (x : Fin (m + p)) :
    funSkel.tensor f g x = funTensor f g x :=
  rfl

@[simp]
theorem funSkel_sym_apply (m n : ℕ) (x : Fin (m + n)) :
    funSkel.sym m n x = blockSwapEquiv m n x :=
  rfl

/-- In `funSkel`, the canonical permutation action `ofPerm e` is the underlying function `e`. -/
@[simp]
theorem funSkel_ofPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    funSkel.ofPerm e = (e : Fin n → Fin n) := by
  let ψ : Equiv.Perm (Fin n) →* EndComp funSkel n :=
    { toFun := fun σ => ⟨(σ : Fin n → Fin n)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have heq : funSkel.ofPermHom n = ψ := by
    apply (TauCeti.permCoxeterSystem n).ext_simple
    intro i
    apply EndComp.ext
    funext x
    apply Fin.ext
    simp only [ψ, TauCeti.permCoxeterSystem_simple]
    change (funSkel.ofPerm (TauCeti.BraidGroup.transposition i) x : ℕ) =
      (TauCeti.BraidGroup.transposition i x : ℕ)
    rw [funSkel.ofPerm_transposition, TauCeti.BraidGroup.val_transposition_apply,
      funSkel.adjSym_def]
    change (castMor (Hom := fun a b => Fin a → Fin b) _ _
      (funTensor (funTensor (_root_.id : Fin i.val → Fin i.val) (blockSwapEquiv 1 1))
        (_root_.id : Fin (n - 2 - i.val) → Fin (n - 2 - i.val))) x : ℕ) = _
    rw [castMor_fun]
    obtain ⟨y, hy⟩ := finSumFinEquiv.surjective
      (finCongr (by omega) x : Fin (i.val + (1 + 1) + (n - 2 - i.val)))
    have hx : (x : ℕ) = (finSumFinEquiv y : ℕ) := by
      simpa using (congrArg Fin.val hy).symm
    rw [← hy]
    simp only [finCongr_apply, Fin.val_cast]
    cases y with
    | inl y12 =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective y12
      cases z with
      | inl a =>
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
          Fin.val_castAdd, Fin.val_castAdd] at hx
        rw [funTensor_apply_left, funTensor_apply_left]
        simp only [Fin.val_castAdd, _root_.id_eq]
        split_ifs <;> omega
      | inr b =>
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.val_castAdd, Fin.val_natAdd] at hx
        rw [funTensor_apply_left, funTensor_apply_right]
        simp only [Fin.val_castAdd, Fin.val_natAdd, blockSwapEquiv_val]
        split_ifs <;> omega
    | inr c =>
      rw [finSumFinEquiv_apply_right]
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd] at hx
      rw [funTensor_apply_right]
      simp only [Fin.val_natAdd, _root_.id_eq]
      split_ifs <;> omega
  exact congrArg (fun φ : Equiv.Perm (Fin n) →* EndComp funSkel n => (φ e).val) heq

/-- Non-commutativity witness: the 2-wire swap in `funSkel` is not the identity. -/
theorem funSkel_sym_ne_id : funSkel.sym 1 1 ≠ funSkel.id 2 := by
  intro h
  have hval := congrArg (fun f : funSkel.Hom 2 2 => ((f ⟨0, by omega⟩ : Fin 2) : ℕ)) h
  have h0 : ((funSkel.sym 1 1 ⟨0, by omega⟩ : Fin 2) : ℕ) = 1 := by
    change ((blockSwapEquiv 1 1 ⟨0, by omega⟩ : Fin 2) : ℕ) = 1
    rw [blockSwapEquiv_val]
    simp
  have h1 : ((funSkel.id 2 ⟨0, by omega⟩ : Fin 2) : ℕ) = 0 := rfl
  omega

/-- Explicit formula for the block swap `funSkel.sym 2 3`. -/
theorem funSkel_sym_two_three (x : Fin (2 + 3)) :
    ((funSkel.sym 2 3 : Fin (2 + 3) → Fin (3 + 2)) x : ℕ) =
      if (x : ℕ) < 2 then (x : ℕ) + 3 else (x : ℕ) - 2 :=
  blockSwapEquiv_val 2 3 x

private theorem castMor_equiv {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (e : Fin m ≃ Fin n) :
    ((castMor (Hom := fun a b => Fin a ≃ Fin b) hm hn e : Fin m' ≃ Fin n') : Fin m' → Fin n') =
      castMor (Hom := fun a b => Fin a → Fin b) hm hn (e : Fin m → Fin n) := by
  subst hm; subst hn; rfl

/-- The PROP of bijections between finite ordinals (`Fin m ≃ Fin n`). -/
def bijSkel : PropObj.{0} where
  Hom m n := Fin m ≃ Fin n
  id n := Equiv.refl (Fin n)
  comp e₁ e₂ := e₁.trans e₂
  id_comp e := Equiv.refl_trans e
  comp_id e := Equiv.trans_refl e
  comp_assoc e₁ e₂ e₃ := Equiv.trans_assoc e₁ e₂ e₃
  tensor e₁ e₂ := finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
  tensor_id m n := Equiv.ext fun x => congrFun (funTensor_id m n) x
  interchange f₁ g₁ f₂ g₂ := Equiv.ext fun x => congrFun (funTensor_interchange f₁ g₁ f₂ g₂) x
  tensor_zero_left f := Equiv.ext fun x => by
    rw [castMor_equiv]; exact congrFun (funTensor_zero_left f) x
  tensor_zero_right f := Equiv.ext fun x => congrFun (funTensor_zero_right f) x
  tensor_assoc f₁ f₂ f₃ := Equiv.ext fun x => by
    rw [castMor_equiv]; exact congrFun (funTensor_assoc f₁ f₂ f₃) x
  sym m n := blockSwapEquiv m n
  sym_inv m n := Equiv.ext fun x => congrFun (blockSwapEquiv_inv m n) x
  sym_nat f g := Equiv.ext fun x => congrFun (blockSwapEquiv_nat f g) x
  sym_zero_left n := Equiv.ext fun x => by
    rw [castMor_equiv]; exact congrFun (blockSwapEquiv_zero_left n) x
  sym_add_right m n k := Equiv.ext fun x => by
    change (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin n)) (blockSwapEquiv m k)).trans finSumFinEquiv))
      (castMor (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_assoc m n k) (Nat.add_assoc n m k)
        (finSumFinEquiv.symm.trans
          ((Equiv.sumCongr (blockSwapEquiv m n) (Equiv.refl (Fin k))).trans finSumFinEquiv)) x) =
      (castMor (Hom := fun a b => Fin a ≃ Fin b)
        rfl (Nat.add_assoc n k m) (blockSwapEquiv m (n + k))) x
    rw [castMor_equiv, castMor_equiv]
    exact congrFun (blockSwapEquiv_add_right m n k) x

@[simp]
theorem bijSkel_hom_def (m n : ℕ) : bijSkel.Hom m n = (Fin m ≃ Fin n) :=
  rfl

@[simp]
theorem bijSkel_id_apply (n : ℕ) (x : Fin n) : (bijSkel.id n : Fin n ≃ Fin n).toFun x = x :=
  rfl

@[simp]
theorem bijSkel_comp_apply {m n k : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin k)
    (x : Fin m) :
    (bijSkel.comp e₁ e₂ : Fin m ≃ Fin k).toFun x = e₂ (e₁ x) :=
  rfl

@[simp]
theorem bijSkel_tensor_apply {m n p q : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin p ≃ Fin q)
    (x : Fin (m + p)) :
    (bijSkel.tensor e₁ e₂ : Fin (m + p) ≃ Fin (n + q)).toFun x = funTensor e₁ e₂ x :=
  rfl

@[simp]
theorem bijSkel_sym_apply (m n : ℕ) (x : Fin (m + n)) :
    (bijSkel.sym m n : Fin (m + n) ≃ Fin (n + m)).toFun x = blockSwapEquiv m n x :=
  rfl

private theorem castMor_subtype_val {P : ∀ m n : ℕ, (Fin m → Fin n) → Prop}
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (f : {g : Fin m → Fin n // P m n g}) :
    (castMor (Hom := fun a b => {g : Fin a → Fin b // P a b g}) hm hn f).val =
      castMor (Hom := fun a b => Fin a → Fin b) hm hn f.val := by
  subst hm; subst hn; rfl

/-- The PROP of injective functions between finite ordinals. -/
def injSkel : PropObj.{0} where
  Hom m n := {f : Fin m → Fin n // Function.Injective f}
  id _ := ⟨_root_.id, Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensor f g :=
    ⟨funTensor f.1 g.1,
      finSumFinEquiv.injective.comp ((f.2.sumMap g.2).comp finSumFinEquiv.symm.injective)⟩
  tensor_id m n := Subtype.ext (funTensor_id m n)
  interchange f₁ g₁ f₂ g₂ := Subtype.ext (funTensor_interchange f₁.1 g₁.1 f₂.1 g₂.1)
  tensor_zero_left f := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Injective f)]
    exact funTensor_zero_left f.1
  tensor_zero_right f := Subtype.ext (funTensor_zero_right f.1)
  tensor_assoc f₁ f₂ f₃ := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Injective f)]
    exact funTensor_assoc f₁.1 f₂.1 f₃.1
  sym m n := ⟨blockSwapEquiv m n, (blockSwapEquiv m n).injective⟩
  sym_inv m n := Subtype.ext (blockSwapEquiv_inv m n)
  sym_nat f g := Subtype.ext (blockSwapEquiv_nat f.1 g.1)
  sym_zero_left n := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Injective f)]
    exact blockSwapEquiv_zero_left n
  sym_add_right m n k := Subtype.ext <| by
    change funTensor (_root_.id : Fin n → Fin n) (blockSwapEquiv m k) ∘
        (castMor (Hom := fun x y => {g : Fin x → Fin y // Function.Injective g})
          (Nat.add_assoc m n k) (Nat.add_assoc n m k)
          ⟨funTensor (blockSwapEquiv m n) (_root_.id : Fin k → Fin k), _⟩).val =
      (castMor (Hom := fun x y => {g : Fin x → Fin y // Function.Injective g})
        rfl (Nat.add_assoc n k m) ⟨blockSwapEquiv m (n + k), _⟩).val
    rw [castMor_subtype_val (P := fun a b f => Function.Injective f),
      castMor_subtype_val (P := fun a b f => Function.Injective f)]
    exact blockSwapEquiv_add_right m n k

@[simp]
theorem injSkel_hom_def (m n : ℕ) :
    injSkel.Hom m n = {f : Fin m → Fin n // Function.Injective f} :=
  rfl

@[simp]
theorem injSkel_id_val (n : ℕ) : (injSkel.id n).val = _root_.id :=
  rfl

@[simp]
theorem injSkel_comp_val {m n k : ℕ}
    (f : injSkel.Hom m n) (g : injSkel.Hom n k) :
    (injSkel.comp f g).val = g.val ∘ f.val :=
  rfl

@[simp]
theorem injSkel_tensor_val {m n p q : ℕ}
    (f : injSkel.Hom m n) (g : injSkel.Hom p q) :
    (injSkel.tensor f g).val = funTensor f.val g.val :=
  rfl

@[simp]
theorem injSkel_sym_val (m n : ℕ) :
    (injSkel.sym m n).val = (blockSwapEquiv m n : Fin (m + n) → Fin (n + m)) :=
  rfl

/-- The PROP of surjective functions between finite ordinals. -/
def surjSkel : PropObj.{0} where
  Hom m n := {f : Fin m → Fin n // Function.Surjective f}
  id _ := ⟨_root_.id, Function.surjective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensor f g :=
    ⟨funTensor f.1 g.1,
      finSumFinEquiv.surjective.comp ((f.2.sumMap g.2).comp finSumFinEquiv.symm.surjective)⟩
  tensor_id m n := Subtype.ext (funTensor_id m n)
  interchange f₁ g₁ f₂ g₂ := Subtype.ext (funTensor_interchange f₁.1 g₁.1 f₂.1 g₂.1)
  tensor_zero_left f := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Surjective f)]
    exact funTensor_zero_left f.1
  tensor_zero_right f := Subtype.ext (funTensor_zero_right f.1)
  tensor_assoc f₁ f₂ f₃ := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Surjective f)]
    exact funTensor_assoc f₁.1 f₂.1 f₃.1
  sym m n := ⟨blockSwapEquiv m n, (blockSwapEquiv m n).surjective⟩
  sym_inv m n := Subtype.ext (blockSwapEquiv_inv m n)
  sym_nat f g := Subtype.ext (blockSwapEquiv_nat f.1 g.1)
  sym_zero_left n := Subtype.ext <| by
    rw [castMor_subtype_val (P := fun a b f => Function.Surjective f)]
    exact blockSwapEquiv_zero_left n
  sym_add_right m n k := Subtype.ext <| by
    change funTensor (_root_.id : Fin n → Fin n) (blockSwapEquiv m k) ∘
        (castMor (Hom := fun x y => {g : Fin x → Fin y // Function.Surjective g})
          (Nat.add_assoc m n k) (Nat.add_assoc n m k)
          ⟨funTensor (blockSwapEquiv m n) (_root_.id : Fin k → Fin k), _⟩).val =
      (castMor (Hom := fun x y => {g : Fin x → Fin y // Function.Surjective g})
        rfl (Nat.add_assoc n k m) ⟨blockSwapEquiv m (n + k), _⟩).val
    rw [castMor_subtype_val (P := fun a b f => Function.Surjective f),
      castMor_subtype_val (P := fun a b f => Function.Surjective f)]
    exact blockSwapEquiv_add_right m n k

@[simp]
theorem surjSkel_hom_def (m n : ℕ) :
    surjSkel.Hom m n = {f : Fin m → Fin n // Function.Surjective f} :=
  rfl

@[simp]
theorem surjSkel_id_val (n : ℕ) : (surjSkel.id n).val = _root_.id :=
  rfl

@[simp]
theorem surjSkel_comp_val {m n k : ℕ}
    (f : surjSkel.Hom m n) (g : surjSkel.Hom n k) :
    (surjSkel.comp f g).val = g.val ∘ f.val :=
  rfl

@[simp]
theorem surjSkel_tensor_val {m n p q : ℕ}
    (f : surjSkel.Hom m n) (g : surjSkel.Hom p q) :
    (surjSkel.tensor f g).val = funTensor f.val g.val :=
  rfl

@[simp]
theorem surjSkel_sym_val (m n : ℕ) :
    (surjSkel.sym m n).val = (blockSwapEquiv m n : Fin (m + n) → Fin (n + m)) :=
  rfl

private theorem castMor_pfun {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (f : Fin m → Option (Fin n)) (x : Fin m') :
    castMor (Hom := fun a b => Fin a → Option (Fin b)) hm hn f x =
      (f (finCongr hm.symm x)).map (finCongr hn) := by
  subst hm; subst hn; simp

/-- Parallel tensor of partial functions `Fin m → Option (Fin n)` and
`Fin p → Option (Fin q)`. -/
def pfunTensor {m n p q : ℕ} (f : Fin m → Option (Fin n)) (g : Fin p → Option (Fin q)) :
    Fin (m + p) → Option (Fin (n + q)) := fun x =>
  match finSumFinEquiv.symm x with
  | .inl i => (f i).map (finSumFinEquiv ∘ Sum.inl)
  | .inr j => (g j).map (finSumFinEquiv ∘ Sum.inr)

theorem pfunTensor_def {m n p q : ℕ} (f : Fin m → Option (Fin n)) (g : Fin p → Option (Fin q)) :
    pfunTensor f g = fun x =>
      match finSumFinEquiv.symm x with
      | .inl i => (f i).map (finSumFinEquiv ∘ Sum.inl)
      | .inr j => (g j).map (finSumFinEquiv ∘ Sum.inr) :=
  rfl

@[simp]
theorem pfunTensor_apply_left {m n p q : ℕ} (f : Fin m → Option (Fin n))
    (g : Fin p → Option (Fin q)) (i : Fin m) :
    pfunTensor f g (Fin.castAdd p i) = (f i).map (Fin.castAdd q) := by
  simp only [pfunTensor, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem pfunTensor_apply_right {m n p q : ℕ} (f : Fin m → Option (Fin n))
    (g : Fin p → Option (Fin q)) (j : Fin p) :
    pfunTensor f g (Fin.natAdd m j) = (g j).map (Fin.natAdd n) := by
  simp only [pfunTensor, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  rfl

/-- The PROP of partial functions between finite ordinals (`Fin m → Option (Fin n)`). -/
def pfunSkel : PropObj.{0} where
  Hom m n := Fin m → Option (Fin n)
  id _ := some
  comp f g := fun x => (f x).bind g
  id_comp _ := rfl
  comp_id f := by funext x; cases f x <;> rfl
  comp_assoc f g h := by funext x; exact Option.bind_assoc (f x) g h
  tensor f g := pfunTensor f g
  tensor_id m n := by
    funext x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    cases y with
    | inl i => simp [finSumFinEquiv_apply_left]
    | inr j => simp [finSumFinEquiv_apply_right]
  interchange f₁ g₁ f₂ g₂ := by
    funext x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    cases y with
    | inl i =>
      rw [finSumFinEquiv_apply_left]
      cases hfi : f₁ i <;> simp [hfi]
    | inr j =>
      rw [finSumFinEquiv_apply_right]
      cases hfj : f₂ j <;> simp [hfj]
  tensor_zero_left {m n} f := by
    funext x
    rw [castMor_pfun]
    have hx : finCongr (Nat.zero_add m).symm x = Fin.natAdd 0 x := by ext; simp
    rw [hx, pfunTensor_apply_right]
    cases f x with
    | none => rfl
    | some y => simp only [Option.map_some]; exact congrArg some (by ext; simp)
  tensor_zero_right {m n} f := by
    funext x
    have hx : (x : Fin (m + 0)) = Fin.castAdd 0 x := by ext; simp
    have hfx : f (Fin.castAdd 0 x) = f x := congrArg f hx.symm
    rw [hx, pfunTensor_apply_left, hfx]
    cases f x with
    | none => rfl
    | some y => simp only [Option.map_some]; exact congrArg some (by ext; simp)
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} f₁ f₂ f₃ := by
    funext x
    rw [castMor_pfun]
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
    cases a with
    | inl i =>
      rw [finSumFinEquiv_apply_left, finCongr_add_assoc_castAdd_castAdd, pfunTensor_apply_left,
        pfunTensor_apply_left, pfunTensor_apply_left]
      cases f₁ i with
      | none => rfl
      | some a => simp only [Option.map_some]; exact congrArg some (by ext; simp)
    | inr jk =>
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective jk
      cases b with
      | inl j =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finCongr_add_assoc_natAdd_castAdd, pfunTensor_apply_left, pfunTensor_apply_right,
          pfunTensor_apply_right, pfunTensor_apply_left]
        cases f₂ j with
        | none => rfl
        | some b => simp only [Option.map_some]; exact congrArg some (by ext; simp)
      | inr k =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finCongr_add_assoc_natAdd_natAdd, pfunTensor_apply_right, pfunTensor_apply_right,
          pfunTensor_apply_right]
        cases f₃ k with
        | none => rfl
        | some c => simp only [Option.map_some]; exact congrArg some (by ext; simp [Nat.add_assoc])
  sym m n := fun x => some (blockSwapEquiv m n x)
  sym_inv m n := by
    funext x; simp only [Option.bind_some]; congr 1; exact congrFun (blockSwapEquiv_inv m n) x
  sym_nat {m n p q} f g := by
    funext x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    cases y with
    | inl i =>
      rw [finSumFinEquiv_apply_left, pfunTensor_apply_left]
      have hbs : (fun z : Fin (m + p) => some (blockSwapEquiv m p z)) (Fin.castAdd p i) =
          some (Fin.natAdd p i) := by
        simp [blockSwapEquiv_castAdd]
      rw [hbs, Option.bind_some, pfunTensor_apply_right]
      cases f i <;> simp
    | inr j =>
      rw [finSumFinEquiv_apply_right, pfunTensor_apply_right]
      have hbs : (fun z : Fin (m + p) => some (blockSwapEquiv m p z)) (Fin.natAdd m j) =
          some (Fin.castAdd m j) := by
        simp [blockSwapEquiv_natAdd]
      rw [hbs, Option.bind_some, pfunTensor_apply_left]
      cases g j <;> simp
  sym_zero_left n := by
    funext x; rw [castMor_pfun]; simp only [Option.map_some]
    have h0 := congrFun (blockSwapEquiv_zero_left n) x
    rw [castMor_fun] at h0
    exact congrArg some h0
  sym_add_right m n k := by
    funext x
    rw [castMor_pfun, castMor_pfun]
    simp only [Option.map_some]
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
    cases a with
    | inl i =>
      rw [finSumFinEquiv_apply_left, finCongr_add_assoc_castAdd_castAdd,
        pfunTensor_apply_left, blockSwapEquiv_castAdd, Option.map_some]
      change (some (finCongr (Nat.add_assoc n m k) (Fin.castAdd k (Fin.natAdd n i)))).bind
        (pfunTensor some fun x => some (blockSwapEquiv m k x)) =
        some (finCongr (Nat.add_assoc n k m) (blockSwapEquiv m (n + k) (Fin.castAdd (n + k) i)))
      have h1 : finCongr (Nat.add_assoc n m k) (Fin.castAdd k (Fin.natAdd n i)) =
          Fin.natAdd n (Fin.castAdd k i) := by ext; simp
      rw [Option.bind_some, h1, pfunTensor_apply_right, blockSwapEquiv_castAdd]
      simp only [Option.map_some]
      congr 1; ext; simp; omega
    | inr jk =>
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective jk
      cases b with
      | inl j =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finCongr_add_assoc_natAdd_castAdd, pfunTensor_apply_left, blockSwapEquiv_natAdd,
          Option.map_some, finCongr_refl, Equiv.refl_apply, blockSwapEquiv_natAdd]
        have h1 : finCongr (Nat.add_assoc n m k) (Fin.castAdd k (Fin.castAdd m j)) =
            Fin.castAdd (m + k) j := by ext; simp
        rw [Option.map_some, Option.bind_some, h1, pfunTensor_apply_left, Option.map_some]
        congr 1
      | inr k' =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finCongr_add_assoc_natAdd_natAdd, pfunTensor_apply_right, Option.map_some,
          finCongr_refl, Equiv.refl_apply, blockSwapEquiv_natAdd]
        have h1 : finCongr (Nat.add_assoc n m k) (Fin.natAdd (n + m) k') =
            Fin.natAdd n (Fin.natAdd m k') := by ext; simp [Nat.add_assoc]
        rw [Option.map_some, Option.bind_some, h1, pfunTensor_apply_right, blockSwapEquiv_natAdd,
          Option.map_some]
        congr 1

@[simp]
theorem pfunSkel_hom_def (m n : ℕ) : pfunSkel.Hom m n = (Fin m → Option (Fin n)) :=
  rfl

@[simp]
theorem pfunSkel_id_apply (n : ℕ) (x : Fin n) : pfunSkel.id n x = some x :=
  rfl

@[simp]
theorem pfunSkel_comp_apply {m n k : ℕ} (f : Fin m → Option (Fin n))
    (g : Fin n → Option (Fin k)) (x : Fin m) :
    pfunSkel.comp f g x = (f x).bind g :=
  rfl

@[simp]
theorem pfunSkel_tensor_apply {m n p q : ℕ} (f : Fin m → Option (Fin n))
    (g : Fin p → Option (Fin q)) (x : Fin (m + p)) :
    pfunSkel.tensor f g x = pfunTensor f g x :=
  rfl

@[simp]
theorem pfunSkel_sym_apply (m n : ℕ) (x : Fin (m + n)) :
    pfunSkel.sym m n x = some (blockSwapEquiv m n x) :=
  rfl

private theorem castMor_rel {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (R : Fin m → Fin n → Prop) (x : Fin m') (y : Fin n') :
    castMor (Hom := fun a b => Fin a → Fin b → Prop) hm hn R x y =
      R (finCongr hm.symm x) (finCongr hn.symm y) := by
  subst hm; subst hn; rfl

/-- Relational composition `R ; S` on finite ordinals. -/
def relComp {m n k : ℕ} (R : Fin m → Fin n → Prop) (S : Fin n → Fin k → Prop) :
    Fin m → Fin k → Prop :=
  fun x z => ∃ y, R x y ∧ S y z

theorem relComp_def {m n k : ℕ} (R : Fin m → Fin n → Prop) (S : Fin n → Fin k → Prop) :
    relComp R S = fun x z => ∃ y, R x y ∧ S y z :=
  rfl

@[simp]
theorem relComp_apply {m n k : ℕ} (R : Fin m → Fin n → Prop) (S : Fin n → Fin k → Prop)
    (x : Fin m) (z : Fin k) :
    relComp R S x z ↔ ∃ y, R x y ∧ S y z :=
  Iff.rfl

/-- Parallel (block-diagonal) tensor of binary relations on finite ordinals. -/
def relTensor {m n p q : ℕ} (R : Fin m → Fin n → Prop) (S : Fin p → Fin q → Prop) :
    Fin (m + p) → Fin (n + q) → Prop := fun x y =>
  match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
  | .inl i, .inl i' => R i i'
  | .inr j, .inr j' => S j j'
  | _, _ => False

theorem relTensor_def {m n p q : ℕ} (R : Fin m → Fin n → Prop) (S : Fin p → Fin q → Prop) :
    relTensor R S = fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl i, .inl i' => R i i'
      | .inr j, .inr j' => S j j'
      | _, _ => False :=
  rfl

@[simp]
theorem relTensor_apply_left_left {m n p q : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin p → Fin q → Prop) (i : Fin m) (i' : Fin n) :
    relTensor R S (Fin.castAdd p i) (Fin.castAdd q i') ↔ R i i' := by
  simp [relTensor]

@[simp]
theorem relTensor_apply_left_right {m n p q : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin p → Fin q → Prop) (i : Fin m) (j' : Fin q) :
    relTensor R S (Fin.castAdd p i) (Fin.natAdd n j') ↔ False := by
  simp [relTensor]

@[simp]
theorem relTensor_apply_right_left {m n p q : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin p → Fin q → Prop) (j : Fin p) (i' : Fin n) :
    relTensor R S (Fin.natAdd m j) (Fin.castAdd q i') ↔ False := by
  simp [relTensor]

@[simp]
theorem relTensor_apply_right_right {m n p q : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin p → Fin q → Prop) (j : Fin p) (j' : Fin q) :
    relTensor R S (Fin.natAdd m j) (Fin.natAdd n j') ↔ S j j' := by
  simp [relTensor]

/-- Graph relation `{(x, y) | f x = y}` associated to a function `f : Fin m → Fin n`. -/
def graphRel {m n : ℕ} (f : Fin m → Fin n) : Fin m → Fin n → Prop :=
  fun x y => f x = y

theorem graphRel_def {m n : ℕ} (f : Fin m → Fin n) :
    graphRel f = fun x y => f x = y :=
  rfl

@[simp]
theorem graphRel_apply {m n : ℕ} (f : Fin m → Fin n) (x : Fin m) (y : Fin n) :
    graphRel f x y ↔ f x = y :=
  Iff.rfl

private theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem graphRel_id {n : ℕ} : graphRel (_root_.id : Fin n → Fin n) = Eq :=
  rfl

private theorem graphRel_comp {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k) :
    graphRel (g ∘ f) = relComp (graphRel f) (graphRel g) := by
  funext x z
  exact propext ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨_, h1, h2⟩ => Eq.trans (congrArg g h1) h2⟩

private theorem graphRel_tensor {m n p q : ℕ} (f : Fin m → Fin n) (g : Fin p → Fin q) :
    graphRel (funTensor f g) = relTensor (graphRel f) (graphRel g) := by
  funext x y
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
  cases a with
  | inl i =>
    cases b with
    | inl i' =>
      simp only [graphRel, finSumFinEquiv_apply_left, funTensor_apply_left,
        relTensor_apply_left_left]
      exact propext Fin.castAdd_inj
    | inr j' =>
      simp only [graphRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        funTensor_apply_left, relTensor_apply_left_right]
      exact propext ⟨fun h => False.elim (castAdd_ne_natAdd (f i) j' h), False.elim⟩
  | inr j =>
    cases b with
    | inl i' =>
      simp only [graphRel, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        funTensor_apply_right, relTensor_apply_right_left]
      exact propext ⟨fun h => False.elim (castAdd_ne_natAdd i' (g j) h.symm), False.elim⟩
    | inr j' =>
      simp only [graphRel, finSumFinEquiv_apply_right, funTensor_apply_right,
        relTensor_apply_right_right]
      exact propext (Fin.natAdd_inj n)

private theorem graphRel_castMor {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (f : Fin m → Fin n) :
    graphRel (castMor (Hom := fun a b => Fin a → Fin b) hm hn f) =
      castMor (Hom := fun a b => Fin a → Fin b → Prop) hm hn (graphRel f) := by
  subst hm; subst hn; rfl

/-- The PROP of binary relations between finite ordinals (`Fin m → Fin n → Prop`). -/
def relSkel : PropObj.{0} where
  Hom m n := Fin m → Fin n → Prop
  id _ := Eq
  comp R S := relComp R S
  id_comp R := by funext x y; exact propext ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨x, rfl, h⟩⟩
  comp_id R := by funext x y; exact propext ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨y, h, rfl⟩⟩
  comp_assoc R S T := by
    funext x w
    exact propext
      ⟨fun ⟨z, ⟨y, h1, h2⟩, h3⟩ => ⟨y, h1, ⟨z, h2, h3⟩⟩,
       fun ⟨y, h1, ⟨z, h2, h3⟩⟩ => ⟨z, ⟨y, h1, h2⟩, h3⟩⟩
  tensor R S := relTensor R S
  tensor_id m n := by
    funext x y
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
    cases a with
    | inl i =>
      cases b with
      | inl i' => simp [finSumFinEquiv_apply_left]
      | inr j' =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          relTensor_apply_left_right]
        exact propext ⟨False.elim, fun h => False.elim (castAdd_ne_natAdd i j' h)⟩
    | inr j =>
      cases b with
      | inl i' =>
        simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          relTensor_apply_right_left]
        exact propext ⟨False.elim, fun h => False.elim (castAdd_ne_natAdd i' j h.symm)⟩
      | inr j' => simp [finSumFinEquiv_apply_right]
  interchange R₁ S₁ R₂ S₂ := by
    funext x z
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective z
    cases a with
    | inl i =>
      cases c with
      | inl i' =>
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, relTensor_apply_left_left]
        refine propext ⟨fun ⟨j, h1, h2⟩ => ⟨Fin.castAdd _ j, ?_, ?_⟩, fun ⟨y, h1, h2⟩ => ?_⟩
        · exact (relTensor_apply_left_left R₁ R₂ i j).mpr h1
        · exact (relTensor_apply_left_left S₁ S₂ j i').mpr h2
        · obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
          cases b with
          | inl j =>
            rw [finSumFinEquiv_apply_left, relTensor_apply_left_left] at h1 h2
            exact ⟨j, h1, h2⟩
          | inr j =>
            rw [finSumFinEquiv_apply_right, relTensor_apply_left_right] at h1
            exact False.elim h1
      | inr j' =>
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, relTensor_apply_left_right]
        refine propext ⟨False.elim, fun ⟨y, h1, h2⟩ => ?_⟩
        obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
        cases b with
        | inl j =>
          rw [finSumFinEquiv_apply_left, relTensor_apply_left_right] at h2
          exact h2
        | inr j =>
          rw [finSumFinEquiv_apply_right, relTensor_apply_left_right] at h1
          exact h1
    | inr j =>
      cases c with
      | inl i' =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, relTensor_apply_right_left]
        refine propext ⟨False.elim, fun ⟨y, h1, h2⟩ => ?_⟩
        obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
        cases b with
        | inl i =>
          rw [finSumFinEquiv_apply_left, relTensor_apply_right_left] at h1
          exact h1
        | inr k =>
          rw [finSumFinEquiv_apply_right, relTensor_apply_right_left] at h2
          exact h2
      | inr j' =>
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, relTensor_apply_right_right]
        refine propext ⟨fun ⟨k, h1, h2⟩ => ⟨Fin.natAdd _ k, ?_, ?_⟩, fun ⟨y, h1, h2⟩ => ?_⟩
        · exact (relTensor_apply_right_right R₁ R₂ j k).mpr h1
        · exact (relTensor_apply_right_right S₁ S₂ k j').mpr h2
        · obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
          cases b with
          | inl i =>
            rw [finSumFinEquiv_apply_left, relTensor_apply_right_left] at h1
            exact False.elim h1
          | inr k =>
            rw [finSumFinEquiv_apply_right, relTensor_apply_right_right] at h1 h2
            exact ⟨k, h1, h2⟩
  tensor_zero_left {m n} R := by
    funext x y
    rw [castMor_rel]
    have hx : finCongr (Nat.zero_add m).symm x = Fin.natAdd 0 x := by ext; simp
    have hy : finCongr (Nat.zero_add n).symm y = Fin.natAdd 0 y := by ext; simp
    rw [hx, hy, relTensor_apply_right_right]
  tensor_zero_right {m n} R := by
    funext x y
    have hx : (x : Fin (m + 0)) = Fin.castAdd 0 x := by ext; simp
    have hy : (y : Fin (n + 0)) = Fin.castAdd 0 y := by ext; simp
    have hR : R (Fin.castAdd 0 x) (Fin.castAdd 0 y) = R x y :=
      congrArg₂ R hx.symm hy.symm
    rw [hx, hy, relTensor_apply_left_left, hR]
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} R₁ R₂ R₃ := by
    funext x y
    rw [castMor_rel]
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
    rcases a with i | jk <;> rcases b with i' | jk'
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
        finCongr_add_assoc_castAdd_castAdd, finCongr_add_assoc_castAdd_castAdd,
        relTensor_apply_left_left, relTensor_apply_left_left, relTensor_apply_left_left]
    · rcases finSumFinEquiv.surjective jk' with ⟨j' | k', rfl⟩
      · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finCongr_add_assoc_castAdd_castAdd, finCongr_add_assoc_natAdd_castAdd,
          relTensor_apply_left_left, relTensor_apply_left_right, relTensor_apply_left_right]
      · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finCongr_add_assoc_castAdd_castAdd, finCongr_add_assoc_natAdd_natAdd,
          relTensor_apply_left_right, relTensor_apply_left_right]
    · rcases finSumFinEquiv.surjective jk with ⟨j | k, rfl⟩
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
          finCongr_add_assoc_natAdd_castAdd, finCongr_add_assoc_castAdd_castAdd,
          relTensor_apply_left_left, relTensor_apply_right_left, relTensor_apply_right_left]
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finCongr_add_assoc_natAdd_natAdd, finCongr_add_assoc_castAdd_castAdd,
          relTensor_apply_right_left, relTensor_apply_right_left]
    · rcases finSumFinEquiv.surjective jk with ⟨j | k, rfl⟩ <;>
        rcases finSumFinEquiv.surjective jk' with ⟨j' | k', rfl⟩
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left, finCongr_add_assoc_natAdd_castAdd,
          finCongr_add_assoc_natAdd_castAdd, relTensor_apply_left_left,
          relTensor_apply_right_right, relTensor_apply_right_right, relTensor_apply_left_left]
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_right, finCongr_add_assoc_natAdd_castAdd,
          finCongr_add_assoc_natAdd_natAdd, relTensor_apply_left_right,
          relTensor_apply_right_right, relTensor_apply_left_right]
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left, finCongr_add_assoc_natAdd_natAdd,
          finCongr_add_assoc_natAdd_castAdd, relTensor_apply_right_left,
          relTensor_apply_right_right, relTensor_apply_right_left]
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_right, finCongr_add_assoc_natAdd_natAdd,
          finCongr_add_assoc_natAdd_natAdd, relTensor_apply_right_right,
          relTensor_apply_right_right, relTensor_apply_right_right]
  sym m n := graphRel (blockSwapEquiv m n)
  sym_inv m n := by
    have h := congrArg graphRel (blockSwapEquiv_inv m n)
    rwa [graphRel_comp, graphRel_id] at h
  sym_nat R S := by
    funext x z
    rcases finSumFinEquiv.surjective x with ⟨i | j, rfl⟩ <;>
      rcases finSumFinEquiv.surjective z with ⟨j' | i', rfl⟩
    · refine propext ⟨fun ⟨y, h1, h2⟩ => ?_, fun ⟨y, h1, h2⟩ => ?_⟩
      · rcases finSumFinEquiv.surjective y with ⟨i' | j, rfl⟩
        · simp only [finSumFinEquiv_apply_left, graphRel_apply, blockSwapEquiv_castAdd] at h2
          exact False.elim (castAdd_ne_natAdd j' i' h2.symm)
        · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            relTensor_apply_left_right] at h1
      · simp only [finSumFinEquiv_apply_left, graphRel_apply, blockSwapEquiv_castAdd] at h1
        subst h1
        simp only [finSumFinEquiv_apply_left, relTensor_apply_right_left] at h2
    · refine propext ⟨fun ⟨y, h1, h2⟩ => ⟨finSumFinEquiv (Sum.inr i), ?_, ?_⟩,
          fun ⟨y, h1, h2⟩ => ⟨finSumFinEquiv (Sum.inl i'), ?_, ?_⟩⟩
      · simp only [finSumFinEquiv_apply_left, graphRel_apply, blockSwapEquiv_castAdd]; rfl
      · rcases finSumFinEquiv.surjective y with ⟨i'' | j, rfl⟩
        · simp only [finSumFinEquiv_apply_left, relTensor_apply_left_left, graphRel_apply,
            blockSwapEquiv_castAdd] at h1 h2
          rw [finSumFinEquiv_apply_right, Fin.natAdd_inj] at h2
          subst h2
          simp only [finSumFinEquiv_apply_right, relTensor_apply_right_right, h1]
        · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            relTensor_apply_left_right] at h1
      · simp only [finSumFinEquiv_apply_left, graphRel_apply, blockSwapEquiv_castAdd] at h1
        subst h1
        simp only [finSumFinEquiv_apply_right, relTensor_apply_right_right] at h2
        simp only [finSumFinEquiv_apply_left, relTensor_apply_left_left, h2]
      · simp only [finSumFinEquiv_apply_left, graphRel_apply, blockSwapEquiv_castAdd]; rfl
    · refine propext ⟨fun ⟨y, h1, h2⟩ => ⟨finSumFinEquiv (Sum.inl j), ?_, ?_⟩,
          fun ⟨y, h1, h2⟩ => ⟨finSumFinEquiv (Sum.inr j'), ?_, ?_⟩⟩
      · simp only [finSumFinEquiv_apply_right, graphRel_apply, blockSwapEquiv_natAdd]; rfl
      · rcases finSumFinEquiv.surjective y with ⟨i | j'', rfl⟩
        · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
            relTensor_apply_right_left] at h1
        · simp only [finSumFinEquiv_apply_right, relTensor_apply_right_right, graphRel_apply,
            blockSwapEquiv_natAdd] at h1 h2
          rw [finSumFinEquiv_apply_left, Fin.castAdd_inj] at h2
          subst h2
          simp only [finSumFinEquiv_apply_left, relTensor_apply_left_left, h1]
      · simp only [finSumFinEquiv_apply_right, graphRel_apply, blockSwapEquiv_natAdd] at h1
        subst h1
        simp only [finSumFinEquiv_apply_left, relTensor_apply_left_left] at h2
        simp only [finSumFinEquiv_apply_right, relTensor_apply_right_right, h2]
      · simp only [finSumFinEquiv_apply_right, graphRel_apply, blockSwapEquiv_natAdd]; rfl
    · refine propext ⟨fun ⟨y, h1, h2⟩ => ?_, fun ⟨y, h1, h2⟩ => ?_⟩
      · rcases finSumFinEquiv.surjective y with ⟨i | j'', rfl⟩
        · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
            relTensor_apply_right_left] at h1
        · simp only [finSumFinEquiv_apply_right, graphRel_apply, blockSwapEquiv_natAdd] at h2
          exact False.elim (castAdd_ne_natAdd j'' i' h2)
      · simp only [finSumFinEquiv_apply_right, graphRel_apply, blockSwapEquiv_natAdd] at h1
        subst h1
        simp only [finSumFinEquiv_apply_right, relTensor_apply_left_right] at h2
  sym_zero_left n := by
    have h := congrArg graphRel (blockSwapEquiv_zero_left n)
    rwa [graphRel_castMor, graphRel_id] at h
  sym_add_right m n k := by
    have h := congrArg graphRel (blockSwapEquiv_add_right m n k)
    rw [graphRel_comp, graphRel_castMor, graphRel_tensor, graphRel_tensor,
      @graphRel_id n, @graphRel_id k] at h
    exact h.trans (graphRel_castMor rfl (Nat.add_assoc n k m) (blockSwapEquiv m (n + k)))

@[simp]
theorem relSkel_hom_def (m n : ℕ) : relSkel.Hom m n = (Fin m → Fin n → Prop) :=
  rfl

@[simp]
theorem relSkel_id_apply (n : ℕ) (x y : Fin n) : relSkel.id n x y ↔ x = y :=
  Iff.rfl

@[simp]
theorem relSkel_comp_apply {m n k : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin n → Fin k → Prop) (x : Fin m) (z : Fin k) :
    relSkel.comp R S x z ↔ ∃ y, R x y ∧ S y z :=
  Iff.rfl

@[simp]
theorem relSkel_tensor_apply {m n p q : ℕ} (R : Fin m → Fin n → Prop)
    (S : Fin p → Fin q → Prop) (x : Fin (m + p)) (y : Fin (n + q)) :
    relSkel.tensor R S x y ↔ relTensor R S x y :=
  Iff.rfl

@[simp]
theorem relSkel_sym_apply (m n : ℕ) (x : Fin (m + n)) (y : Fin (n + m)) :
    relSkel.sym m n x y ↔ blockSwapEquiv m n x = y :=
  Iff.rfl

end PropObj

end

end CategoryTheory
