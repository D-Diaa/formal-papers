module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2FundDuality

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tensor Powers and Braiding Specialization for $U_v(\mathfrak{g}_2)$

Building on `G2FundDuality`, this module develops tensor powers
$P_n = V(\omega_1)^{\otimes n}$ of the $7$-dimensional fundamental module of
$U_v(\mathfrak{g}_2)$:

- `g2FundPow`: recursive tensor power $P_n$ indexed by `g2FundPowIdx n`, with canonical coordinate
  equivalence `g2PowVecEquiv : g2FundPowIdx n ≃ (Fin n → Fin 7)` and permutation linear maps
  `permLin`.
- Structural `G2ModHom`s `g2SplitHom`, `g2AssocPowHom`, `g2LeftUnitorPowHom`, `peelLeftHom`, and
  their `Equiv`-level monoidal coherence identities.
- Laurent integrality and `mapMat` base-change specialization of `g2Braiding` and `g2BraidingInv`
  on all tensor powers `P_m ⊗ P_n`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

/-! ### 1. Tensor Powers `g2FundPow`, Coordinate Equivalence, and `permLin` -/

section FundPowers

/-- Index type for basis vectors of the $n$-fold tensor power $P_n = V(\omega_1)^{\otimes n}$. -/
def g2FundPowIdx : ℕ → Type
  | 0 => Unit
  | n + 1 => g2FundPowIdx n × Fin 7

instance instFintypeG2FundPowIdx : ∀ n : ℕ, Fintype (g2FundPowIdx n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd (g2FundPowIdx n) (Fin 7) (instFintypeG2FundPowIdx n) inferInstance

instance instDecidableEqG2FundPowIdx : ∀ n : ℕ, DecidableEq (g2FundPowIdx n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
      @instDecidableEqProd (g2FundPowIdx n) (Fin 7) (instDecidableEqG2FundPowIdx n) inferInstance

/-- Coordinate tuple `Fin n → Fin 7` attached to an index of `g2FundPowIdx n`. -/
def g2ToVec : ∀ {n : ℕ}, g2FundPowIdx n → (Fin n → Fin 7)
  | 0, _ => Fin.elim0
  | _ + 1, (p, a) => Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a

/-- Inverse map constructing an index of `g2FundPowIdx n` from a tuple `Fin n → Fin 7`. -/
def g2OfVec : ∀ {n : ℕ}, (Fin n → Fin 7) → g2FundPowIdx n
  | 0, _ => ()
  | _ + 1, f => (g2OfVec (Fin.init f), f (Fin.last _))

/-- Equivalence identifying `g2FundPowIdx n` with `Fin n → Fin 7`. -/
def g2PowVecEquiv (n : ℕ) : g2FundPowIdx n ≃ (Fin n → Fin 7) where
  toFun := g2ToVec
  invFun := g2OfVec
  left_inv := by
    induction n with
    | zero => intro ⟨⟩; rfl
    | succ n ih =>
      intro ⟨p, a⟩
      change (g2OfVec (Fin.init (Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a)),
        Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a (Fin.last n)) = _
      rw [Fin.init_snoc, Fin.snoc_last, ih p]
  right_inv := by
    induction n with
    | zero => intro f; funext i; exact Fin.elim0 i
    | succ n ih =>
      intro f
      change Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec (g2OfVec (Fin.init f))) (f (Fin.last n)) = f
      rw [ih (Fin.init f), Fin.snoc_init_self]

lemma g2ToVec_inj {n : ℕ} {p q : g2FundPowIdx n} (h : g2ToVec p = g2ToVec q) : p = q :=
  (g2PowVecEquiv n).injective h

@[simp] lemma g2ToVec_zero (u : g2FundPowIdx 0) : g2ToVec u = Fin.elim0 := rfl

@[simp] lemma g2ToVec_succ {n : ℕ} (p : g2FundPowIdx n) (a : Fin 7) :
    g2ToVec (n := n + 1) (p, a) = Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a := rfl

/-- Weight of a basis index in `g2FundPowIdx n`. -/
def g2PowWt : ∀ {n : ℕ}, g2FundPowIdx n → ℤ × ℤ
  | 0, _ => (0, 0)
  | _ + 1, p => g2PowWt p.1 + g2FundWt p.2

@[simp] lemma g2PowWt_zero (u : g2FundPowIdx 0) : g2PowWt u = (0, 0) := rfl

@[simp] lemma g2PowWt_succ {n : ℕ} (p : g2FundPowIdx n) (a : Fin 7) :
    g2PowWt (n := n + 1) (p, a) = g2PowWt p + g2FundWt a := rfl

lemma g2PowWt_eq_sum {n : ℕ} (p : g2FundPowIdx n) :
    g2PowWt p = ∑ i : Fin n, g2FundWt (g2ToVec p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, a⟩
    rw [Fin.sum_univ_castSucc]
    simp only [g2PowWt_succ, g2ToVec_succ, Fin.snoc_castSucc, Fin.snoc_last, ih p]

/-- Cast equivalence `g2FundPowIdx a ≃ g2FundPowIdx b` along an equality `a = b`. -/
def g2CastIdx {a b : ℕ} (h : a = b) : g2FundPowIdx a ≃ g2FundPowIdx b :=
  Equiv.cast (congrArg g2FundPowIdx h)

lemma g2ToVec_castIdx {a b : ℕ} (h : a = b) (p : g2FundPowIdx a) (i : Fin b) :
    g2ToVec (g2CastIdx h p) i = g2ToVec p (Fin.cast h.symm i) := by
  subst h; rfl

/-- Splitting equivalence `g2FundPowIdx (m + n) ≃ g2FundPowIdx m × g2FundPowIdx n`. -/
def g2SplitEquiv (m : ℕ) : ∀ n : ℕ, g2FundPowIdx (m + n) ≃ g2FundPowIdx m × g2FundPowIdx n
  | 0 => (Equiv.prodPUnit _).symm
  | n + 1 => ((g2SplitEquiv m n).prodCongr (Equiv.refl (Fin 7))).trans (Equiv.prodAssoc _ _ _)

lemma g2ToVec_split_left {m n : ℕ} (p : g2FundPowIdx (m + n)) (i : Fin m) :
    g2ToVec (g2SplitEquiv m n p).1 i = g2ToVec p (Fin.castAdd n i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, a⟩
    change g2ToVec (g2SplitEquiv m n p).1 i =
      Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a (Fin.castAdd (n + 1) i)
    rw [show Fin.castAdd (n + 1) i = (Fin.castAdd n i).castSucc from rfl,
      Fin.snoc_castSucc, ih p]

lemma g2ToVec_split_right {m n : ℕ} (p : g2FundPowIdx (m + n)) (j : Fin n) :
    g2ToVec (g2SplitEquiv m n p).2 j = g2ToVec p (Fin.natAdd m j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rcases p with ⟨p, a⟩
    refine Fin.lastCases ?_ ?_ j
    · have hL : (g2SplitEquiv m (n + 1) (p, a)).2 = ((g2SplitEquiv m n p).2, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_last,
        show Fin.natAdd m (Fin.last n) = Fin.last (m + n) by ext; simp]
      exact (Fin.snoc_last (α := fun _ ↦ Fin 7) a (g2ToVec p)).symm
    · intro k
      have hL : (g2SplitEquiv m (n + 1) (p, a)).2 = ((g2SplitEquiv m n p).2, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_castSucc,
        show Fin.natAdd m k.castSucc = (Fin.natAdd m k).castSucc by ext; simp,
        g2ToVec_succ, Fin.snoc_castSucc, ih p k]

/-- Associator index equivalence `g2FundPowIdx ((m + n) + p) ≃ g2FundPowIdx (m + (n + p))`. -/
def g2AssocIdx (m n : ℕ) : ∀ p : ℕ, g2FundPowIdx ((m + n) + p) ≃ g2FundPowIdx (m + (n + p))
  | 0 => Equiv.refl _
  | p + 1 => (g2AssocIdx m n p).prodCongr (Equiv.refl (Fin 7))

lemma g2ToVec_assocIdx (m n p : ℕ) (x : g2FundPowIdx ((m + n) + p)) (i : Fin (m + (n + p))) :
    g2ToVec (g2AssocIdx m n p x) i = g2ToVec x (Fin.cast (Nat.add_assoc m n p).symm i) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rcases x with ⟨x, a⟩
    refine Fin.lastCases ?_ ?_ i
    · have hcast : Fin.cast (Nat.add_assoc m n (p + 1)).symm (Fin.last (m + (n + p))) =
          Fin.last ((m + n).add p) := by ext; simp [Nat.add_assoc]
      change Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec (g2AssocIdx m n p x)) a
          (Fin.last (m + (n + p))) =
        Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec x) a
          (Fin.cast (Nat.add_assoc m n (p + 1)).symm (Fin.last (m + (n + p))))
      rw [hcast, Fin.snoc_last]
      exact (Fin.snoc_last (α := fun _ ↦ Fin 7) a (g2ToVec x)).symm
    · intro k
      have hL : g2AssocIdx m n (p + 1) (x, a) = (g2AssocIdx m n p x, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_castSucc,
        show Fin.cast (Nat.add_assoc m n (p + 1)).symm k.castSucc =
          (Fin.cast (Nat.add_assoc m n p).symm k).castSucc by ext; simp,
        g2ToVec_succ, Fin.snoc_castSucc, ih x k]

lemma g2AssocIdx_eq_castIdx (m n p : ℕ) :
    g2AssocIdx m n p = g2CastIdx (Nat.add_assoc m n p) := by
  ext x; apply g2ToVec_inj; funext i
  rw [g2ToVec_assocIdx, g2ToVec_castIdx]

/-- Left-unitor index equivalence `g2FundPowIdx (0 + n) ≃ g2FundPowIdx n`. -/
def g2LeftUnitorIdx : ∀ n : ℕ, g2FundPowIdx (0 + n) ≃ g2FundPowIdx n
  | 0 => Equiv.refl _
  | n + 1 => (g2LeftUnitorIdx n).prodCongr (Equiv.refl (Fin 7))

lemma g2ToVec_leftUnitorIdx (n : ℕ) (x : g2FundPowIdx (0 + n)) (i : Fin n) :
    g2ToVec (g2LeftUnitorIdx n x) i = g2ToVec x (Fin.cast (Nat.zero_add n).symm i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases x with ⟨x, a⟩
    refine Fin.lastCases ?_ ?_ i
    · have hL : g2LeftUnitorIdx (n + 1) (x, a) = (g2LeftUnitorIdx n x, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_last,
        show Fin.cast (Nat.zero_add (n + 1)).symm (Fin.last n) = Fin.last (0 + n) by
          ext; simp]
      exact (Fin.snoc_last (α := fun _ ↦ Fin 7) a (g2ToVec x)).symm
    · intro k
      have hL : g2LeftUnitorIdx (n + 1) (x, a) = (g2LeftUnitorIdx n x, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_castSucc,
        show Fin.cast (Nat.zero_add (n + 1)).symm k.castSucc =
          (Fin.cast (Nat.zero_add n).symm k).castSucc by ext; simp,
        g2ToVec_succ, Fin.snoc_castSucc, ih x k]

lemma g2LeftUnitorIdx_eq_castIdx (n : ℕ) :
    g2LeftUnitorIdx n = g2CastIdx (Nat.zero_add n) := by
  ext x; apply g2ToVec_inj; funext i
  rw [g2ToVec_leftUnitorIdx, g2ToVec_castIdx]

/-- Left-peeling equivalence `g2FundPowIdx (n + 1) ≃ Fin 7 × g2FundPowIdx n`. -/
def peelLeftEquiv : ∀ n : ℕ, g2FundPowIdx (n + 1) ≃ Fin 7 × g2FundPowIdx n
  | 0 => Equiv.prodComm Unit (Fin 7)
  | n + 1 => ((peelLeftEquiv n).prodCongr (Equiv.refl (Fin 7))).trans (Equiv.prodAssoc _ _ _)

lemma g2ToVec_peelLeft_fst {n : ℕ} (x : g2FundPowIdx (n + 1)) :
    (peelLeftEquiv n x).1 = g2ToVec x 0 := by
  induction n with
  | zero => rcases x with ⟨⟨⟩, a⟩; rfl
  | succ n ih =>
    rcases x with ⟨x, a⟩
    change (peelLeftEquiv n x).1 = Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec x) a 0
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc, ih x]

lemma g2ToVec_peelLeft_snd {n : ℕ} (x : g2FundPowIdx (n + 1)) (i : Fin n) :
    g2ToVec (peelLeftEquiv n x).2 i = g2ToVec x i.succ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases x with ⟨x, a⟩
    refine Fin.lastCases ?_ ?_ i
    · have hL : (peelLeftEquiv (n + 1) (x, a)).2 = ((peelLeftEquiv n x).2, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_last,
        show (Fin.last n).succ = Fin.last (n + 1) from rfl, g2ToVec_succ, Fin.snoc_last]
    · intro k
      have hL : (peelLeftEquiv (n + 1) (x, a)).2 = ((peelLeftEquiv n x).2, a) := rfl
      rw [hL, g2ToVec_succ, Fin.snoc_castSucc,
        show k.castSucc.succ = k.succ.castSucc from rfl,
        g2ToVec_succ, Fin.snoc_castSucc, ih x k]

lemma g2ToVec_peelLeft_symm {n : ℕ} (a : Fin 7) (q : g2FundPowIdx n) :
    g2ToVec ((peelLeftEquiv n).symm (a, q)) = Fin.cons a (g2ToVec q) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero, ← g2ToVec_peelLeft_fst, Equiv.apply_symm_apply]
  · intro k
    rw [Fin.cons_succ, ← g2ToVec_peelLeft_snd, Equiv.apply_symm_apply]

/-- Nested reversal involution `revPow n` on `g2FundPowIdx n`, reversing tensor order and
applying `g2FundRev` to every coordinate. -/
def revPow : ∀ n : ℕ, g2FundPowIdx n ≃ g2FundPowIdx n
  | 0 => Equiv.refl Unit
  | n + 1 =>
      ((revPow n).prodCongr ⟨g2FundRev, g2FundRev, g2FundRev_rev, g2FundRev_rev⟩).trans <|
        (Equiv.prodComm _ _).trans (peelLeftEquiv n).symm

lemma g2ToVec_revPow {n : ℕ} (x : g2FundPowIdx n) (i : Fin n) :
    g2ToVec (revPow n x) i = g2FundRev (g2ToVec x i.rev) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases x with ⟨p, a⟩
    change g2ToVec ((peelLeftEquiv n).symm (g2FundRev a, revPow n p)) i =
      g2FundRev (Fin.snoc (α := fun _ ↦ Fin 7) (g2ToVec p) a i.rev)
    rw [g2ToVec_peelLeft_symm]
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, Fin.rev_zero, Fin.snoc_last]
    · intro k
      rw [Fin.cons_succ, Fin.rev_succ, Fin.snoc_castSucc, ih p k]

@[simp] lemma revPow_revPow {n : ℕ} (x : g2FundPowIdx n) : revPow n (revPow n x) = x := by
  apply g2ToVec_inj; funext i
  rw [g2ToVec_revPow, g2ToVec_revPow, Fin.rev_rev, g2FundRev_rev]

lemma revPow_symm_eq (n : ℕ) : (revPow n).symm = revPow n := by
  ext x; exact (revPow n).injective (by simp)

lemma g2PowWt_revPow {n : ℕ} (x : g2FundPowIdx n) : g2PowWt (revPow n x) = -g2PowWt x := by
  rw [g2PowWt_eq_sum, g2PowWt_eq_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, g2ToVec_revPow, g2FundWt_rev]

lemma g2SplitEquiv_revPow (m n : ℕ) (y : g2FundPowIdx (n + m)) :
    g2SplitEquiv m n (revPow (m + n) (g2CastIdx (Nat.add_comm n m) y)) =
      (revPow m (g2SplitEquiv n m y).2, revPow n (g2SplitEquiv n m y).1) := by
  refine Prod.ext (g2ToVec_inj (funext fun i ↦ ?_)) (g2ToVec_inj (funext fun j ↦ ?_))
  · rw [g2ToVec_split_left, g2ToVec_revPow, g2ToVec_castIdx, g2ToVec_revPow, g2ToVec_split_right]
    congr 2; ext; simp [Fin.rev]; omega
  · rw [g2ToVec_split_right, g2ToVec_revPow, g2ToVec_castIdx, g2ToVec_revPow, g2ToVec_split_left]
    congr 2; ext; simp [Fin.rev]; omega

lemma g2SplitEquiv_assoc (m n p : ℕ) (x : g2FundPowIdx ((m + n) + p)) :
    g2SplitEquiv m (n + p) (g2AssocIdx m n p x) =
      let s := g2SplitEquiv (m + n) p x
      let t := g2SplitEquiv m n s.1
      (t.1, (g2SplitEquiv n p).symm (t.2, s.2)) := by
  refine Prod.ext (g2ToVec_inj (funext fun i ↦ ?_)) (g2ToVec_inj (funext fun j ↦ ?_))
  · rw [g2ToVec_split_left, g2ToVec_assocIdx, g2ToVec_split_left, g2ToVec_split_left]
    rfl
  · rw [g2ToVec_split_right, g2ToVec_assocIdx]
    by_cases hj : j.1 < n
    · let j1 : Fin n := ⟨j.1, hj⟩
      have hjeq : j = Fin.castAdd p j1 := by ext; rfl
      rw [hjeq, ← g2ToVec_split_left, Equiv.apply_symm_apply,
        g2ToVec_split_right, g2ToVec_split_left]
      rfl
    · let j2 : Fin p := ⟨j.1 - n, by omega⟩
      have hjeq : j = Fin.natAdd n j2 := by ext; simp [j2]; omega
      rw [hjeq, ← g2ToVec_split_right, Equiv.apply_symm_apply, g2ToVec_split_right]
      congr 1; ext; simp [j2]; omega

lemma g2SplitEquiv_leftUnitor (n : ℕ) (x : g2FundPowIdx (0 + n)) :
    (g2SplitEquiv 0 n x).2 = g2LeftUnitorIdx n x := by
  apply g2ToVec_inj; funext i
  rw [g2ToVec_split_right, g2ToVec_leftUnitorIdx]
  congr 1; ext; simp

/-! ### 2. Permutation Linear Maps `permLin` and Monoidal `G2ModHom`s -/

section PermLin

variable {F : Type*} [Field F]

/-- Linear permutation map induced by an index equivalence `e : α ≃ β`. -/
def permLin {α β : Type*} (e : α ≃ β) : (α → F) →ₗ[F] (β → F) where
  toFun x b := x (e.symm b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma permLin_apply {α β : Type*} (e : α ≃ β) (x : α → F) (b : β) :
    permLin e x b = x (e.symm b) := rfl

lemma permLin_single {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (a : α) :
    permLin (F := F) e (Pi.single a 1) = Pi.single (e a) 1 := by
  funext b
  simp only [permLin_apply, Pi.single_apply]
  by_cases h : b = e a
  · subst h; simp
  · have h' : e.symm b ≠ a := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

@[simp] lemma permLin_refl {α : Type*} :
    permLin (F := F) (Equiv.refl α) = LinearMap.id := by
  ext x a; rfl

lemma permLin_trans {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    permLin (F := F) (e₁.trans e₂) = permLin e₂ ∘ₗ permLin e₁ := by
  ext x c; rfl

lemma permLin_comp_symm {α β : Type*} (e : α ≃ β) :
    permLin (F := F) e ∘ₗ permLin e.symm = LinearMap.id := by
  rw [← permLin_trans, Equiv.symm_trans_self, permLin_refl]

lemma permLin_symm_comp {α β : Type*} (e : α ≃ β) :
    permLin (F := F) e.symm ∘ₗ permLin e = LinearMap.id := by
  rw [← permLin_trans, Equiv.self_trans_symm, permLin_refl]

lemma permLin_prodCongr {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) :
    permLin (F := F) (e₁.prodCongr e₂) = kronMap (permLin e₁) (permLin e₂) := by
  classical
  refine linMap_ext_single fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ ?_
  rw [permLin_single, kronMap_single, permLin_single, permLin_single]
  by_cases h1 : b₁ = e₁ a₁ <;> by_cases h2 : b₂ = e₂ a₂ <;> simp [h1, h2]

lemma permLin_prodAssoc {α β γ : Type*} :
    permLin (F := F) (Equiv.prodAssoc α β γ) = assocLin := by
  ext x ⟨a, ⟨b, c⟩⟩; rfl

lemma permLin_prodAssoc_symm {α β γ : Type*} :
    permLin (F := F) (Equiv.prodAssoc α β γ).symm = assocLinInv := by
  ext x ⟨⟨a, b⟩, c⟩; rfl

lemma hasMatEntries_permLin {α β : Type*} [DecidableEq α]
    (R : Subring F) (e : α ≃ β) : HasMatEntries R (permLin (F := F) e) := by
  classical
  intro a b
  rw [permLin_single, Pi.single_apply]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma mapMat_permLin {F' : Type*} [Field F'] {α β : Type*} [Fintype α]
    [DecidableEq α] {R : Subring F} (φ : R →+* F') (e : α ≃ β) :
    mapMat φ (permLin (F := F) e) (hasMatEntries_permLin R e) = permLin e := by
  classical
  refine mapMat_eq_of_entries φ (permLin e) (hasMatEntries_permLin R e) (permLin e) fun a b ↦ ?_
  rw [permLin_single, Pi.single_apply]
  by_cases h : b = e a
  · subst h
    have h1 : (⟨permLin (F := F) e (Pi.single a 1) (e a),
        hasMatEntries_permLin R e a (e a)⟩ : R) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one]; simp
  · have hne : e.symm b ≠ a := fun he ↦ h (by rw [← he, Equiv.apply_symm_apply])
    have h0 : (⟨permLin (F := F) e (Pi.single a 1) b,
        hasMatEntries_permLin R e a b⟩ : R) = 0 :=
      Subtype.ext (by simp [hne])
    rw [h0, map_zero]; simp [h]

lemma permLin_symm_comm {α β : Type*} (e : α ≃ β)
    {A : Module.End F (α → F)} {B : Module.End F (β → F)}
    (h : permLin e ∘ₗ A = B ∘ₗ permLin e) :
    permLin e.symm ∘ₗ B = A ∘ₗ permLin e.symm := by
  calc permLin e.symm ∘ₗ B
      = permLin e.symm ∘ₗ (B ∘ₗ (permLin e ∘ₗ permLin e.symm)) := by
        rw [permLin_comp_symm, LinearMap.comp_id]
    _ = permLin e.symm ∘ₗ ((B ∘ₗ permLin e) ∘ₗ permLin e.symm) := by
        simp only [LinearMap.comp_assoc]
    _ = (permLin e.symm ∘ₗ permLin e) ∘ₗ A ∘ₗ permLin e.symm := by
        rw [← h]; simp only [LinearMap.comp_assoc]
    _ = A ∘ₗ permLin e.symm := by rw [permLin_symm_comp, LinearMap.id_comp]

end PermLin

section FundPowMod

variable {F : Type*} [Field F]

/-- Raising operator $E_i$ on $P_n = V(\omega_1)^{\otimes n}$. -/
def g2PowActE (v : Fˣ) : ∀ (n : ℕ), Fin 2 → Module.End F (g2FundPowIdx n → F)
  | 0, _ => 0
  | n + 1, i =>
      kronMap (g2PowActE v n i) LinearMap.id +
        kronMap (diagEnd fun p ↦ (v : F) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)))
          (g2FundActE v i)

/-- Lowering operator $F_i$ on $P_n = V(\omega_1)^{\otimes n}$. -/
def g2PowActF (v : Fˣ) : ∀ (n : ℕ), Fin 2 → Module.End F (g2FundPowIdx n → F)
  | 0, _ => 0
  | n + 1, i =>
      kronMap (g2PowActF v n i)
        (diagEnd fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))) +
        kronMap LinearMap.id (g2FundActF v i)

lemma g2Pow_spec {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    (∀ i a b, g2PowActE v n i (Pi.single b 1) a ≠ 0 →
      g2PowWt a = g2PowWt b + g2SimpleRoot i) ∧
    (∀ i a b, g2PowActF v n i (Pi.single b 1) a ≠ 0 →
      g2PowWt a = g2PowWt b - g2SimpleRoot i) ∧
    (∀ i j, g2PowActE v n i ∘ₗ g2PowActF v n j - g2PowActF v n j ∘ₗ g2PowActE v n i =
      if i = j then
        (g2Denom v i)⁻¹ •
          (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (g2PowWt a) (g2SimpleRoot i)) -
            diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (g2PowWt a) (g2SimpleRoot i))))
      else 0) ∧
    (∀ ν (x : G2Free F ν), x ∈ g2Rad v ν → evalFree (g2PowActE v n) ν x = 0) ∧
    (∀ ν (x : G2Free F ν), x ∈ g2Rad v ν → evalFree (g2PowActF v n) ν x = 0) := by
  induction n with
  | zero =>
    let T := G2WeightMod.trivial F v
    exact ⟨T.actE_wt, T.actF_wt, T.actEF_comm, T.actE_rad, T.actF_rad⟩
  | succ n ih =>
    let M : G2WeightMod F v :=
      { ι := g2FundPowIdx n
        fintype := instFintypeG2FundPowIdx n
        decEq := instDecidableEqG2FundPowIdx n
        wt := g2PowWt
        actE := g2PowActE v n
        actF := g2PowActF v n
        actE_wt := ih.1
        actF_wt := ih.2.1
        actEF_comm := ih.2.2.1
        actE_rad := ih.2.2.2.1
        actF_rad := ih.2.2.2.2 }
    let P := M.tensor (g2FundMod v hv hv2)
    exact ⟨P.actE_wt, P.actF_wt, P.actEF_comm, P.actE_rad, P.actF_rad⟩

/-- $n$-fold tensor power $P_n = V(\omega_1)^{\otimes n}$ as a `G2WeightMod F v` with index type
definitionally `g2FundPowIdx n` and weight function definitionally `g2PowWt`. -/
def g2FundPow (v : Fˣ) (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    G2WeightMod F v where
  ι := g2FundPowIdx n
  fintype := instFintypeG2FundPowIdx n
  decEq := instDecidableEqG2FundPowIdx n
  wt := g2PowWt
  actE := g2PowActE v n
  actF := g2PowActF v n
  actE_wt := (g2Pow_spec hv hv2 n).1
  actF_wt := (g2Pow_spec hv hv2 n).2.1
  actEF_comm := (g2Pow_spec hv hv2 n).2.2.1
  actE_rad := (g2Pow_spec hv hv2 n).2.2.2.1
  actF_rad := (g2Pow_spec hv hv2 n).2.2.2.2

lemma g2FundPow_zero {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    g2FundPow v hv hv2 0 = G2WeightMod.trivial F v := rfl

lemma g2FundPow_succ {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    g2FundPow v hv hv2 (n + 1) = (g2FundPow v hv hv2 n).tensor (g2FundMod v hv hv2) := rfl

@[simp] lemma g2FundPow_wt {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (n : ℕ) (p : g2FundPowIdx n) :
    (g2FundPow v hv hv2 n).wt p = g2PowWt p := rfl

/-- Helper transferring a `G2ModHom` structure along an equality of underlying linear maps. -/
def g2ModHomOfEq {v : Fˣ} {M N : G2WeightMod F v} (f : G2ModHom M N)
    (g : (M.ι → F) →ₗ[F] (N.ι → F)) (h : f.toFun = g) : G2ModHom M N where
  toFun := g
  map_wt a b hb := f.map_wt a b (by rwa [h])
  map_E i := by rw [← h]; exact f.map_E i
  map_F i := by rw [← h]; exact f.map_F i

/-- Right unitor `M ⊗ 1 → M` as a `G2ModHom`. -/
def g2RightUnitorHom {v : Fˣ} (M : G2WeightMod F v) :
    G2ModHom (M.tensor (G2WeightMod.trivial F v)) M where
  toFun := permLin (Equiv.prodPUnit M.ι)
  map_wt := fun ⟨a, u⟩ b h ↦ by
    have hba : b = a := by
      by_contra hne
      apply h
      change (Pi.single (a, u) (1 : F) : M.ι × Unit → F) (b, ()) = 0
      exact Pi.single_eq_of_ne (fun he ↦ hne (Prod.mk.inj he).1) 1
    subst hba; change M.wt b = M.wt b + (0, 0); simp
  map_E i := by
    let idU : Module.End F (Unit → F) := LinearMap.id
    let tE : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actE i
    refine linMap_ext_single fun ⟨a, u⟩ b ↦ ?_
    change (kronMap (M.actE i) idU + kronMap (M.opK i) tE) (Pi.single (a, u) (1 : F)) (b, ()) =
      M.actE i (permLin (Equiv.prodPUnit M.ι) (Pi.single (a, u) 1)) b
    have hu : u = () := rfl
    subst hu
    rw [permLin_single, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tE = 0 := rfl
    rw [h0]; simp [idU]
  map_F i := by
    let idM : Module.End F (M.ι → F) := LinearMap.id
    let tF : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actF i
    let tKi : Module.End F (Unit → F) := (G2WeightMod.trivial F v).opKInv i
    have htKi : tKi = diagEnd (fun _ : Unit ↦
        (v : F) ^ (-g2WeightForm3 (0, 0) (g2SimpleRoot i))) :=
      G2WeightMod.opKInv_eq_diag (G2WeightMod.trivial F v) i
    refine linMap_ext_single fun ⟨a, u⟩ b ↦ ?_
    change (kronMap (M.actF i) tKi + kronMap idM tF) (Pi.single (a, u) (1 : F)) (b, ()) =
      M.actF i (permLin (Equiv.prodPUnit M.ι) (Pi.single (a, u) 1)) b
    have hu : u = () := rfl
    subst hu
    rw [permLin_single, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tF = 0 := rfl
    have hKi : tKi (Pi.single () (1 : F)) () = 1 := by
      rw [htKi, diagEnd_apply]; simp [g2WeightForm3_eq]
    rw [h0, hKi]; simp

/-- Inverse right unitor `M → M ⊗ 1` as a `G2ModHom`. -/
def g2RightUnitorInvHom {v : Fˣ} (M : G2WeightMod F v) :
    G2ModHom M (M.tensor (G2WeightMod.trivial F v)) where
  toFun := permLin (Equiv.prodPUnit M.ι).symm
  map_wt := fun a ⟨b, u⟩ h ↦ by
    have hba : b = a := by
      by_contra hne
      apply h
      change (Pi.single a (1 : F) : M.ι → F) b = 0
      exact Pi.single_eq_of_ne hne 1
    subst hba; change M.wt b + (0, 0) = M.wt b; simp
  map_E i := permLin_symm_comm (Equiv.prodPUnit M.ι) ((g2RightUnitorHom M).map_E i)
  map_F i := permLin_symm_comm (Equiv.prodPUnit M.ι) ((g2RightUnitorHom M).map_F i)

/-- Splitting isomorphism `P_{m + n} → P_m ⊗ P_n` as a `G2ModHom` whose underlying map is
`permLin (g2SplitEquiv m n)`. -/
def g2SplitHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m : ℕ) :
    ∀ n : ℕ, G2ModHom (g2FundPow v hv hv2 (m + n))
      ((g2FundPow v hv hv2 m).tensor (g2FundPow v hv hv2 n))
  | 0 => g2RightUnitorInvHom (g2FundPow v hv hv2 m)
  | n + 1 =>
      (g2AssocHom (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) (g2FundMod v hv hv2)).comp
        ((g2SplitHom hv hv2 m n).tensor (G2ModHom.id (g2FundMod v hv hv2)))

lemma g2SplitHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    (g2SplitHom hv hv2 m n).toFun = permLin (g2SplitEquiv m n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine linMap_ext_single (ι := g2FundPowIdx (m + n) × Fin 7)
      (κ := g2FundPowIdx m × (g2FundPowIdx n × Fin 7)) fun ⟨p, a⟩ ⟨q, ⟨r, b⟩⟩ ↦ ?_
    change (kronMap (ι := g2FundPowIdx (m + n)) (κ := Fin 7)
      (ι' := g2FundPowIdx m × g2FundPowIdx n) (κ' := Fin 7)
      (g2SplitHom hv hv2 m n).toFun LinearMap.id)
      (Pi.single (p, a) (1 : F)) ((q, r), b) =
      (Pi.single (p, a) (1 : F) : g2FundPowIdx (m + n) × Fin 7 → F)
        ((g2SplitEquiv m n).symm (q, r), b)
    rw [ih, kronMap_single, permLin_single, LinearMap.id_apply]
    by_cases h1 : (q, r) = g2SplitEquiv m n p <;> by_cases h2 : b = a
    · simp [h1, h2]
    · simp [h1, h2]
    · have hne : (g2SplitEquiv m n).symm (q, r) ≠ p :=
        fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
      simp [h1, h2, hne]
    · simp [h1, h2]

/-- Inverse splitting isomorphism `P_m ⊗ P_n → P_{m + n}` as a `G2ModHom` with underlying map
`permLin (g2SplitEquiv m n).symm`. -/
def g2SplitInvHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    G2ModHom ((g2FundPow v hv hv2 m).tensor (g2FundPow v hv hv2 n))
      (g2FundPow v hv hv2 (m + n)) where
  toFun := permLin (g2SplitEquiv m n).symm
  map_wt a b h := by
    have heq : b = (g2SplitEquiv m n).symm a := by
      by_contra hne; apply h
      change (Pi.single a (1 : F) : g2FundPowIdx m × g2FundPowIdx n → F)
        (g2SplitEquiv m n b) = 0
      exact Pi.single_eq_of_ne (fun e ↦ hne
        (((g2SplitEquiv m n).symm_apply_apply b).symm.trans
          (congrArg (g2SplitEquiv m n).symm e))) 1
    subst heq
    have hw := (g2SplitHom hv hv2 m n).map_wt ((g2SplitEquiv m n).symm a) a (by
      rw [g2SplitHom_toFun]
      change (Pi.single ((g2SplitEquiv m n).symm a) (1 : F) : g2FundPowIdx (m + n) → F)
        ((g2SplitEquiv m n).symm a) ≠ 0
      simp)
    exact hw.symm
  map_E i := by
    have hE := (g2SplitHom hv hv2 m n).map_E i
    rw [g2SplitHom_toFun] at hE
    exact permLin_symm_comm (g2SplitEquiv m n) hE
  map_F i := by
    have hF := (g2SplitHom hv hv2 m n).map_F i
    rw [g2SplitHom_toFun] at hF
    exact permLin_symm_comm (g2SplitEquiv m n) hF

lemma g2SplitInvHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    (g2SplitInvHom hv hv2 m n).toFun = permLin (g2SplitEquiv m n).symm := rfl

/-- Left-peeling isomorphism `P_{n + 1} → V ⊗ P_n` as a `G2ModHom` with underlying map
`permLin (peelLeftEquiv n)`. -/
def peelLeftHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ n : ℕ, G2ModHom (g2FundPow v hv hv2 (n + 1))
      ((g2FundMod v hv hv2).tensor (g2FundPow v hv hv2 n))
  | 0 =>
      (g2RightUnitorInvHom (g2FundMod v hv hv2)).comp
        (g2LeftUnitorHom (g2FundMod v hv hv2))
  | n + 1 =>
      (g2AssocHom (g2FundMod v hv hv2) (g2FundPow v hv hv2 n) (g2FundMod v hv hv2)).comp
        ((peelLeftHom hv hv2 n).tensor (G2ModHom.id (g2FundMod v hv hv2)))

lemma peelLeftHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    (peelLeftHom hv hv2 n).toFun = permLin (peelLeftEquiv n) := by
  induction n with
  | zero => ext x ⟨a, ⟨⟩⟩; rfl
  | succ n ih =>
    refine linMap_ext_single (ι := g2FundPowIdx (n + 1) × Fin 7)
      (κ := Fin 7 × (g2FundPowIdx n × Fin 7)) fun ⟨p, a⟩ ⟨c, ⟨r, b⟩⟩ ↦ ?_
    change (kronMap (ι := g2FundPowIdx (n + 1)) (κ := Fin 7)
      (ι' := Fin 7 × g2FundPowIdx n) (κ' := Fin 7)
      (peelLeftHom hv hv2 n).toFun LinearMap.id)
      (Pi.single (p, a) (1 : F)) ((c, r), b) =
      (Pi.single (p, a) (1 : F) : g2FundPowIdx (n + 1) × Fin 7 → F)
        ((peelLeftEquiv n).symm (c, r), b)
    rw [ih, kronMap_single, permLin_single, LinearMap.id_apply]
    by_cases h1 : (c, r) = peelLeftEquiv n p <;> by_cases h2 : b = a
    · simp [h1, h2]
    · simp [h1, h2]
    · have hne : (peelLeftEquiv n).symm (c, r) ≠ p :=
        fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
      simp [h1, h2, hne]
    · simp [h1, h2]

/-- Inverse left-peeling isomorphism `V ⊗ P_n → P_{n + 1}` as a `G2ModHom`. -/
def peelLeftInvHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) :
    G2ModHom ((g2FundMod v hv hv2).tensor (g2FundPow v hv hv2 n))
      (g2FundPow v hv hv2 (n + 1)) where
  toFun := permLin (peelLeftEquiv n).symm
  map_wt a b h := by
    have heq : b = (peelLeftEquiv n).symm a := by
      by_contra hne; apply h
      change (Pi.single a (1 : F) : Fin 7 × g2FundPowIdx n → F) (peelLeftEquiv n b) = 0
      exact Pi.single_eq_of_ne (fun e ↦ hne
        (((peelLeftEquiv n).symm_apply_apply b).symm.trans
          (congrArg (peelLeftEquiv n).symm e))) 1
    subst heq
    exact ((peelLeftHom hv hv2 n).map_wt ((peelLeftEquiv n).symm a) a (by
      rw [peelLeftHom_toFun]
      change (Pi.single ((peelLeftEquiv n).symm a) (1 : F) : g2FundPowIdx (n + 1) → F)
        ((peelLeftEquiv n).symm a) ≠ 0
      simp)).symm
  map_E i := by
    have hE := (peelLeftHom hv hv2 n).map_E i
    rw [peelLeftHom_toFun] at hE
    exact permLin_symm_comm (peelLeftEquiv n) hE
  map_F i := by
    have hF := (peelLeftHom hv hv2 n).map_F i
    rw [peelLeftHom_toFun] at hF
    exact permLin_symm_comm (peelLeftEquiv n) hF

/-- Cast isomorphism `P_a → P_b` along `a = b` with underlying map `permLin (g2CastIdx h)`. -/
def g2CastPowHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {a b : ℕ} (h : a = b) :
    G2ModHom (g2FundPow v hv hv2 a) (g2FundPow v hv hv2 b) :=
  g2ModHomOfEq (by subst h; exact G2ModHom.id _) (permLin (g2CastIdx h))
    (by subst h; ext x a; rfl)

lemma g2CastPowHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {a b : ℕ} (h : a = b) :
    (g2CastPowHom hv hv2 h).toFun = permLin (g2CastIdx h) := rfl

end FundPowMod

/-! ### 3. Braiding Laurent Integrality and Specialization on `g2FundPow` -/

section BraidingPowers

variable {F : Type*} [Field F] {v : Fˣ}

/-- Braiding with the trivial module on the left is `swapLin`. -/
lemma g2Braiding_trivial_left (N : G2WeightMod F v) :
    g2Braiding (G2WeightMod.trivial F v) N = swapLin := by
  refine linMap_ext_single fun ⟨u, b⟩ ⟨b', u'⟩ ↦ ?_
  rw [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, LinearMap.comp_apply,
    g2DiagD_def, diagEnd_apply]
  have hspan : (G2WeightMod.trivial F v).heightSpan = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ ↦ by
      change (g2Height (0, 0) - g2Height (0, 0)).toNat ≤ 0; rw [sub_self]; rfl)
  have hbox : g2DegBox (min (G2WeightMod.trivial F v).heightSpan N.heightSpan) = {(0, 0)} := by
    rw [hspan, Nat.zero_min]; ext ⟨a, b⟩; simp [mem_g2DegBox_iff]
  rw [g2Theta_def, g2ThetaBox_def, hbox, Finset.sum_singleton, g2ThetaTerm_zero,
    LinearMap.id_apply]
  change (v : F) ^ g2WeightForm3 (0, 0) (N.wt b') * _ = _
  simp [g2WeightForm3_eq, swapLin_apply]

/-- Braiding with the trivial module on the right is `swapLin`. -/
lemma g2Braiding_trivial_right (M : G2WeightMod F v) :
    g2Braiding M (G2WeightMod.trivial F v) = swapLin := by
  refine linMap_ext_single fun ⟨a, u⟩ ⟨u', a'⟩ ↦ ?_
  rw [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, LinearMap.comp_apply,
    g2DiagD_def, diagEnd_apply]
  have hspan : (G2WeightMod.trivial F v).heightSpan = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ ↦ by
      change (g2Height (0, 0) - g2Height (0, 0)).toNat ≤ 0; rw [sub_self]; rfl)
  have hbox : g2DegBox (min M.heightSpan (G2WeightMod.trivial F v).heightSpan) = {(0, 0)} := by
    rw [hspan, Nat.min_zero]; ext ⟨a, b⟩; simp [mem_g2DegBox_iff]
  rw [g2Theta_def, g2ThetaBox_def, hbox, Finset.sum_singleton, g2ThetaTerm_zero,
    LinearMap.id_apply]
  change (v : F) ^ g2WeightForm3 (M.wt a') (0, 0) * _ = _
  simp [g2WeightForm3_eq, swapLin_apply]

lemma g2BraidingInv_trivial_left (N : G2WeightMod F v) :
    g2BraidingInv (G2WeightMod.trivial F v) N = swapLin := by
  have h := g2BraidingInv_comp (G2WeightMod.trivial F v) N
  rw [g2Braiding_trivial_left] at h
  have hsw : swapLin (F := F) (ι := (G2WeightMod.trivial F v).ι) (κ := N.ι) ∘ₗ
      swapLin = LinearMap.id := by ext x ⟨b, u⟩; rfl
  calc g2BraidingInv (G2WeightMod.trivial F v) N
      = g2BraidingInv (G2WeightMod.trivial F v) N ∘ₗ (swapLin ∘ₗ swapLin) := by
        rw [hsw, LinearMap.comp_id]
    _ = (g2BraidingInv (G2WeightMod.trivial F v) N ∘ₗ swapLin) ∘ₗ swapLin :=
        (LinearMap.comp_assoc _ _ _).symm
    _ = swapLin := by rw [h, LinearMap.id_comp]

lemma g2BraidingInv_trivial_right (M : G2WeightMod F v) :
    g2BraidingInv M (G2WeightMod.trivial F v) = swapLin := by
  have h := g2BraidingInv_comp M (G2WeightMod.trivial F v)
  rw [g2Braiding_trivial_right] at h
  have hsw : swapLin (F := F) (ι := M.ι) (κ := (G2WeightMod.trivial F v).ι) ∘ₗ
      swapLin = LinearMap.id := by ext x ⟨u, a⟩; rfl
  calc g2BraidingInv M (G2WeightMod.trivial F v)
      = g2BraidingInv M (G2WeightMod.trivial F v) ∘ₗ (swapLin ∘ₗ swapLin) := by
        rw [hsw, LinearMap.comp_id]
    _ = (g2BraidingInv M (G2WeightMod.trivial F v) ∘ₗ swapLin) ∘ₗ swapLin :=
        (LinearMap.comp_assoc _ _ _).symm
    _ = swapLin := by rw [h, LinearMap.id_comp]

/-- Inverse right braiding hexagon. -/
lemma g2BraidingInv_tensor_right (M N P : G2WeightMod F v) :
    g2BraidingInv M (N.tensor P) =
      assocLin ∘ₗ kronMap (g2BraidingInv M N) LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id (g2BraidingInv M P) ∘ₗ assocLin := by
  let R : ((N.ι × P.ι) × M.ι → F) →ₗ[F] (M.ι × (N.ι × P.ι) → F) := assocLin ∘ₗ
    kronMap (g2BraidingInv M N) (LinearMap.id : Module.End F (P.ι → F)) ∘ₗ assocLinInv ∘ₗ
    kronMap (LinearMap.id : Module.End F (N.ι → F)) (g2BraidingInv M P) ∘ₗ assocLin
  have hB : (g2Braiding M (N.tensor P) :
      (M.ι × (N.ι × P.ι) → F) →ₗ[F] ((N.ι × P.ι) × M.ι → F)) =
      assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
        kronMap (g2Braiding M N) LinearMap.id ∘ₗ assocLinInv :=
    g2Braiding_tensor_right M N P
  let B : (M.ι × (N.ι × P.ι) → F) →ₗ[F] ((N.ι × P.ι) × M.ι → F) :=
    g2Braiding M (N.tensor P)
  have hcomp : B ∘ₗ R = LinearMap.id := by
    rw [show B = _ from hB]
    dsimp only [R]
    have h1 : kronMap (g2Braiding M N) (LinearMap.id : Module.End F (P.ι → F)) ∘ₗ
        kronMap (g2BraidingInv M N) LinearMap.id = LinearMap.id := by
      rw [kronMap_comp, g2Braiding_comp_inv, LinearMap.id_comp, kronMap_id]
    have h2 : kronMap (LinearMap.id : Module.End F (N.ι → F)) (g2Braiding M P) ∘ₗ
        kronMap LinearMap.id (g2BraidingInv M P) = LinearMap.id := by
      rw [kronMap_comp, LinearMap.id_comp, g2Braiding_comp_inv, kronMap_id]
    calc (assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
            kronMap (g2Braiding M N) LinearMap.id ∘ₗ assocLinInv) ∘ₗ
          (assocLin ∘ₗ kronMap (g2BraidingInv M N) LinearMap.id ∘ₗ assocLinInv ∘ₗ
            kronMap LinearMap.id (g2BraidingInv M P) ∘ₗ assocLin)
        = assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
            kronMap (g2Braiding M N) LinearMap.id ∘ₗ
            ((assocLinInv ∘ₗ assocLin) ∘ₗ kronMap (g2BraidingInv M N) LinearMap.id ∘ₗ
              assocLinInv ∘ₗ kronMap LinearMap.id (g2BraidingInv M P) ∘ₗ assocLin) := by
          simp only [LinearMap.comp_assoc]
      _ = assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ assocLin ∘ₗ
            ((kronMap (g2Braiding M N) LinearMap.id ∘ₗ
              kronMap (g2BraidingInv M N) LinearMap.id) ∘ₗ
            assocLinInv ∘ₗ kronMap LinearMap.id (g2BraidingInv M P) ∘ₗ assocLin) := by
          rw [assocLinInv_comp, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = assocLinInv ∘ₗ kronMap LinearMap.id (g2Braiding M P) ∘ₗ
            ((assocLin ∘ₗ assocLinInv) ∘ₗ
              kronMap LinearMap.id (g2BraidingInv M P) ∘ₗ assocLin) := by
          rw [h1, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = assocLinInv ∘ₗ (kronMap LinearMap.id (g2Braiding M P) ∘ₗ
            kronMap LinearMap.id (g2BraidingInv M P)) ∘ₗ assocLin := by
          rw [assocLin_comp_inv, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [h2, LinearMap.id_comp, assocLinInv_comp]
  let Bi : ((N.ι × P.ι) × M.ι → F) →ₗ[F] (M.ι × (N.ι × P.ι) → F) :=
    g2BraidingInv M (N.tensor P)
  have hBi : Bi ∘ₗ B = LinearMap.id := g2BraidingInv_comp M (N.tensor P)
  calc Bi = Bi ∘ₗ (B ∘ₗ R) := by rw [hcomp, LinearMap.comp_id]
    _ = (Bi ∘ₗ B) ∘ₗ R := (LinearMap.comp_assoc _ _ _).symm
    _ = R := by rw [hBi, LinearMap.id_comp]

/-- Inverse left braiding hexagon. -/
lemma g2BraidingInv_tensor_left (M N P : G2WeightMod F v) :
    g2BraidingInv (M.tensor N) P =
      assocLinInv ∘ₗ kronMap LinearMap.id (g2BraidingInv N P) ∘ₗ assocLin ∘ₗ
        kronMap (g2BraidingInv M P) LinearMap.id ∘ₗ assocLinInv := by
  let R : (P.ι × (M.ι × N.ι) → F) →ₗ[F] ((M.ι × N.ι) × P.ι → F) := assocLinInv ∘ₗ
    kronMap (LinearMap.id : Module.End F (M.ι → F)) (g2BraidingInv N P) ∘ₗ assocLin ∘ₗ
    kronMap (g2BraidingInv M P) (LinearMap.id : Module.End F (N.ι → F)) ∘ₗ assocLinInv
  have hB : (g2Braiding (M.tensor N) P :
      ((M.ι × N.ι) × P.ι → F) →ₗ[F] (P.ι × (M.ι × N.ι) → F)) =
      assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id (g2Braiding N P) ∘ₗ assocLin :=
    g2Braiding_tensor_left M N P
  let B : ((M.ι × N.ι) × P.ι → F) →ₗ[F] (P.ι × (M.ι × N.ι) → F) :=
    g2Braiding (M.tensor N) P
  have hcomp : B ∘ₗ R = LinearMap.id := by
    rw [show B = _ from hB]
    dsimp only [R]
    have h1 : kronMap (LinearMap.id : Module.End F (M.ι → F)) (g2Braiding N P) ∘ₗ
        kronMap LinearMap.id (g2BraidingInv N P) = LinearMap.id := by
      rw [kronMap_comp, LinearMap.id_comp, g2Braiding_comp_inv, kronMap_id]
    have h2 : kronMap (g2Braiding M P) (LinearMap.id : Module.End F (N.ι → F)) ∘ₗ
        kronMap (g2BraidingInv M P) LinearMap.id = LinearMap.id := by
      rw [kronMap_comp, g2Braiding_comp_inv, LinearMap.id_comp, kronMap_id]
    calc (assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
            kronMap LinearMap.id (g2Braiding N P) ∘ₗ assocLin) ∘ₗ
          (assocLinInv ∘ₗ kronMap LinearMap.id (g2BraidingInv N P) ∘ₗ assocLin ∘ₗ
            kronMap (g2BraidingInv M P) LinearMap.id ∘ₗ assocLinInv)
        = assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
            kronMap LinearMap.id (g2Braiding N P) ∘ₗ
            ((assocLin ∘ₗ assocLinInv) ∘ₗ kronMap LinearMap.id (g2BraidingInv N P) ∘ₗ
              assocLin ∘ₗ kronMap (g2BraidingInv M P) LinearMap.id ∘ₗ assocLinInv) := by
          simp only [LinearMap.comp_assoc]
      _ = assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ assocLinInv ∘ₗ
            ((kronMap LinearMap.id (g2Braiding N P) ∘ₗ
              kronMap LinearMap.id (g2BraidingInv N P)) ∘ₗ
            assocLin ∘ₗ kronMap (g2BraidingInv M P) LinearMap.id ∘ₗ assocLinInv) := by
          rw [assocLin_comp_inv, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = assocLin ∘ₗ kronMap (g2Braiding M P) LinearMap.id ∘ₗ
            ((assocLinInv ∘ₗ assocLin) ∘ₗ
              kronMap (g2BraidingInv M P) LinearMap.id ∘ₗ assocLinInv) := by
          rw [h1, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = assocLin ∘ₗ (kronMap (g2Braiding M P) LinearMap.id ∘ₗ
            kronMap (g2BraidingInv M P) LinearMap.id) ∘ₗ assocLinInv := by
          rw [assocLinInv_comp, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [h2, LinearMap.id_comp, assocLin_comp_inv]
  let Bi : (P.ι × (M.ι × N.ι) → F) →ₗ[F] ((M.ι × N.ι) × P.ι → F) :=
    g2BraidingInv (M.tensor N) P
  have hBi : Bi ∘ₗ B = LinearMap.id := g2BraidingInv_comp (M.tensor N) P
  calc Bi = Bi ∘ₗ (B ∘ₗ R) := by rw [hcomp, LinearMap.comp_id]
    _ = (Bi ∘ₗ B) ∘ₗ R := (LinearMap.comp_assoc _ _ _).symm
    _ = R := by rw [hBi, LinearMap.id_comp]

private lemma hasMatEntries_assocLin {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (R : Subring F) :
    HasMatEntries R (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) := by
  rw [← permLin_prodAssoc]; exact hasMatEntries_permLin R _

private lemma hasMatEntries_assocLinInv {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (R : Subring F) :
    HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ)) := by
  rw [← permLin_prodAssoc_symm]; exact hasMatEntries_permLin R _

private lemma mapMat_assocLin {F' : Type*} [Field F'] {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {R : Subring F} (φ : R →+* F') :
    mapMat φ (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) (hasMatEntries_assocLin R) =
      assocLin := by
  rw [show mapMat φ assocLin (hasMatEntries_assocLin R) =
      mapMat φ (permLin (Equiv.prodAssoc α β γ)) (hasMatEntries_permLin R _) from
    mapMat_eq_of_entries φ _ _ _ fun a b ↦ by rw [mapMat_single]; rfl,
    mapMat_permLin, permLin_prodAssoc]

private lemma mapMat_assocLinInv {F' : Type*} [Field F'] {α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {R : Subring F} (φ : R →+* F') :
    mapMat φ (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ))
      (hasMatEntries_assocLinInv R) =
      assocLinInv := by
  rw [show mapMat φ assocLinInv (hasMatEntries_assocLinInv R) =
      mapMat φ (permLin (Equiv.prodAssoc α β γ).symm) (hasMatEntries_permLin R _) from
    mapMat_eq_of_entries φ _ _ _ fun a b ↦ by rw [mapMat_single]; rfl,
    mapMat_permLin, permLin_prodAssoc_symm]

private lemma g2Braiding_fundPow_fund_laurent (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ m : ℕ, IsLaurentMap v (g2Braiding (g2FundPow v hv hv2 m) (g2FundMod v hv hv2))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2Braiding (G2WeightMod.trivial F v) _)
      rw [g2Braiding_trivial_left]; exact hasMatEntries_swapLin _
  | m + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2Braiding ((g2FundPow v hv hv2 m).tensor (g2FundMod v hv hv2)) (g2FundMod v hv hv2))
      rw [g2Braiding_tensor_left]
      exact (hasMatEntries_assocLin _).comp <|
        ((g2Braiding_fundPow_fund_laurent hv hv2 m).kronMap (hasMatEntries_id _)).comp <|
        (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2Braiding_fund_laurent hv hv2)).comp
        (hasMatEntries_assocLin _)

/-- `g2Braiding P_m P_n` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem g2Braiding_fundPow_laurent (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m : ℕ) :
    ∀ n : ℕ, IsLaurentMap v (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2Braiding _ (G2WeightMod.trivial F v))
      rw [g2Braiding_trivial_right]; exact hasMatEntries_swapLin _
  | n + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2Braiding (g2FundPow v hv hv2 m) ((g2FundPow v hv hv2 n).tensor (g2FundMod v hv hv2)))
      rw [g2Braiding_tensor_right]
      exact (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2Braiding_fundPow_fund_laurent hv hv2 m)).comp <|
        (hasMatEntries_assocLin _).comp <|
        ((g2Braiding_fundPow_laurent hv hv2 m n).kronMap (hasMatEntries_id _)).comp
        (hasMatEntries_assocLinInv _)

private lemma g2BraidingInv_fundPow_fund_laurent (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    ∀ m : ℕ, IsLaurentMap v (g2BraidingInv (g2FundPow v hv hv2 m) (g2FundMod v hv hv2))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2BraidingInv (G2WeightMod.trivial F v) _)
      rw [g2BraidingInv_trivial_left]; exact hasMatEntries_swapLin _
  | m + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2BraidingInv ((g2FundPow v hv hv2 m).tensor (g2FundMod v hv hv2)) (g2FundMod v hv hv2))
      rw [g2BraidingInv_tensor_left]
      exact (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2BraidingInv_fund_laurent hv hv2)).comp <|
        (hasMatEntries_assocLin _).comp <|
        ((g2BraidingInv_fundPow_fund_laurent hv hv2 m).kronMap (hasMatEntries_id _)).comp
        (hasMatEntries_assocLinInv _)

/-- `g2BraidingInv P_m P_n` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem g2BraidingInv_fundPow_laurent (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m : ℕ) :
    ∀ n : ℕ, IsLaurentMap v (g2BraidingInv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n))
  | 0 => by
      change HasMatEntries (laurentSubring v) (g2BraidingInv _ (G2WeightMod.trivial F v))
      rw [g2BraidingInv_trivial_right]; exact hasMatEntries_swapLin _
  | n + 1 => by
      change HasMatEntries (laurentSubring v)
        (g2BraidingInv (g2FundPow v hv hv2 m) ((g2FundPow v hv hv2 n).tensor (g2FundMod v hv hv2)))
      rw [g2BraidingInv_tensor_right]
      exact (hasMatEntries_assocLin _).comp <|
        ((g2BraidingInv_fundPow_laurent hv hv2 m n).kronMap (hasMatEntries_id _)).comp <|
        (hasMatEntries_assocLinInv _).comp <|
        ((hasMatEntries_id _).kronMap (g2BraidingInv_fundPow_fund_laurent hv hv2 m)).comp
        (hasMatEntries_assocLin _)

lemma mapMat_congr {F' : Type*} [Field F'] {α β : Type*} [Fintype α] [DecidableEq α]
    {R : Subring F} (φ : R →+* F') {f g : (α → F) →ₗ[F] (β → F)}
    (hf : HasMatEntries R f) (hg : HasMatEntries R g) (h : f = g) :
    mapMat φ f hf = mapMat φ g hg := by
  subst h; rfl

private lemma mapMat_braid_step_left {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {f : (α × γ → F) →ₗ[F] (γ × α → F)} {g : (β × γ → F) →ₗ[F] (γ × β → F)}
    {f' : (α × γ → F') →ₗ[F'] (γ × α → F')} {g' : (β × γ → F') →ₗ[F'] (γ × β → F')}
    {hf : HasMatEntries R f} {hg : HasMatEntries R g}
    (hmap_f : mapMat φ f hf = f') (hmap_g : mapMat φ g hg = g')
    {B : ((α × β) × γ → F) →ₗ[F] (γ × (α × β) → F)} (hB : HasMatEntries R B)
    (heq : B = assocLin ∘ₗ kronMap f LinearMap.id ∘ₗ assocLinInv ∘ₗ
      kronMap LinearMap.id g ∘ₗ assocLin) :
    mapMat φ B hB =
      assocLin ∘ₗ kronMap f' LinearMap.id ∘ₗ assocLinInv ∘ₗ
        kronMap LinearMap.id g' ∘ₗ assocLin := by
  have h1 : HasMatEntries R (assocLin (F := F) (ι := α) (κ := β) (τ := γ)) :=
    hasMatEntries_assocLin R
  have h2 : HasMatEntries R (kronMap (LinearMap.id (R := F) (M := α → F)) g) :=
    (hasMatEntries_id R).kronMap hg
  have h3 : HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := γ) (τ := β)) :=
    hasMatEntries_assocLinInv R
  have h4 : HasMatEntries R (kronMap f (LinearMap.id (R := F) (M := β → F))) :=
    hf.kronMap (hasMatEntries_id R)
  have h5 : HasMatEntries R (assocLin (F := F) (ι := γ) (κ := α) (τ := β)) :=
    hasMatEntries_assocLin R
  have h21 := h2.comp h1
  have h321 := h3.comp h21
  have h4321 := h4.comp h321
  refine (mapMat_congr φ hB (h5.comp h4321) heq).trans ?_
  rw [mapMat_comp φ h5 h4321, mapMat_comp φ h4 h321, mapMat_comp φ h3 h21, mapMat_comp φ h2 h1,
    mapMat_kronMap φ hf (hasMatEntries_id R), mapMat_kronMap φ (hasMatEntries_id R) hg,
    mapMat_assocLin, mapMat_assocLinInv, mapMat_assocLin, mapMat_id, mapMat_id, hmap_f, hmap_g]

private lemma mapMat_braid_step_right {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {f : (α × β → F) →ₗ[F] (β × α → F)} {g : (α × γ → F) →ₗ[F] (γ × α → F)}
    {f' : (α × β → F') →ₗ[F'] (β × α → F')} {g' : (α × γ → F') →ₗ[F'] (γ × α → F')}
    {hf : HasMatEntries R f} {hg : HasMatEntries R g}
    (hmap_f : mapMat φ f hf = f') (hmap_g : mapMat φ g hg = g')
    {B : (α × (β × γ) → F) →ₗ[F] ((β × γ) × α → F)} (hB : HasMatEntries R B)
    (heq : B = assocLinInv ∘ₗ kronMap LinearMap.id g ∘ₗ assocLin ∘ₗ
      kronMap f LinearMap.id ∘ₗ assocLinInv) :
    mapMat φ B hB =
      assocLinInv ∘ₗ kronMap LinearMap.id g' ∘ₗ assocLin ∘ₗ
        kronMap f' LinearMap.id ∘ₗ assocLinInv := by
  have h1 : HasMatEntries R (assocLinInv (F := F) (ι := α) (κ := β) (τ := γ)) :=
    hasMatEntries_assocLinInv R
  have h2 : HasMatEntries R (kronMap f (LinearMap.id (R := F) (M := γ → F))) :=
    hf.kronMap (hasMatEntries_id R)
  have h3 : HasMatEntries R (assocLin (F := F) (ι := β) (κ := α) (τ := γ)) :=
    hasMatEntries_assocLin R
  have h4 : HasMatEntries R (kronMap (LinearMap.id (R := F) (M := β → F)) g) :=
    (hasMatEntries_id R).kronMap hg
  have h5 : HasMatEntries R (assocLinInv (F := F) (ι := β) (κ := γ) (τ := α)) :=
    hasMatEntries_assocLinInv R
  have h21 := h2.comp h1
  have h321 := h3.comp h21
  have h4321 := h4.comp h321
  refine (mapMat_congr φ hB (h5.comp h4321) heq).trans ?_
  rw [mapMat_comp φ h5 h4321, mapMat_comp φ h4 h321, mapMat_comp φ h3 h21, mapMat_comp φ h2 h1,
    mapMat_kronMap φ (hasMatEntries_id R) hg, mapMat_kronMap φ hf (hasMatEntries_id R),
    mapMat_assocLinInv, mapMat_assocLin, mapMat_assocLinInv, mapMat_id, mapMat_id, hmap_f, hmap_g]

private lemma mapMat_g2Braiding_fundPow_fund {F' : Type*} [Field F'] {R : Subring F}
    (φ : R →+* F')
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    ∀ m : ℕ,
      mapMat φ (g2Braiding (g2FundPow v hv hv2 m) (g2FundMod v hv hv2))
        ((g2Braiding_fundPow_fund_laurent hv hv2 m).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
        g2Braiding (g2FundPow v' hv' hv2' m) (g2FundMod v' hv' hv2')
  | 0 => by
      have hL : (g2Braiding (g2FundPow v hv hv2 0) (g2FundMod v hv hv2) :
          (Unit × Fin 7 → F) →ₗ[F] (Fin 7 × Unit → F)) = swapLin :=
        g2Braiding_trivial_left _
      have hR : (g2Braiding (g2FundPow v' hv' hv2' 0) (g2FundMod v' hv' hv2') :
          (Unit × Fin 7 → F') →ₗ[F'] (Fin 7 × Unit → F')) = swapLin :=
        g2Braiding_trivial_left _
      exact (mapMat_congr φ _ (hasMatEntries_swapLin R) hL).trans
        ((mapMat_swapLin φ).trans hR.symm)
  | m + 1 => by
      have hm := mapMat_g2Braiding_fundPow_fund φ hv hv2 hv' hv2' hvR hvInvR hφ m
      have hff := mapMat_g2Braiding_fund φ hv hv2 hv' hv2' hvR hvInvR hφ
      have heq1 : (g2Braiding (g2FundPow v hv hv2 (m + 1)) (g2FundMod v hv hv2) :
          ((g2FundPowIdx m × Fin 7) × Fin 7 → F) →ₗ[F]
            (Fin 7 × (g2FundPowIdx m × Fin 7) → F)) =
          assocLin ∘ₗ
          kronMap (g2Braiding (g2FundPow v hv hv2 m) (g2FundMod v hv hv2)) LinearMap.id
          ∘ₗ assocLinInv ∘ₗ
          kronMap LinearMap.id (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2))
          ∘ₗ assocLin :=
        g2Braiding_tensor_left (g2FundPow v hv hv2 m) (g2FundMod v hv hv2)
          (g2FundMod v hv hv2)
      have heq2 : (g2Braiding (g2FundPow v' hv' hv2' (m + 1)) (g2FundMod v' hv' hv2') :
          ((g2FundPowIdx m × Fin 7) × Fin 7 → F') →ₗ[F']
            (Fin 7 × (g2FundPowIdx m × Fin 7) → F')) =
          assocLin ∘ₗ
          kronMap (g2Braiding (g2FundPow v' hv' hv2' m) (g2FundMod v' hv' hv2')) LinearMap.id
          ∘ₗ assocLinInv ∘ₗ
          kronMap LinearMap.id (g2Braiding (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2'))
          ∘ₗ assocLin :=
        g2Braiding_tensor_left (g2FundPow v' hv' hv2' m) (g2FundMod v' hv' hv2')
          (g2FundMod v' hv' hv2')
      exact (mapMat_braid_step_left φ hm hff _ heq1).trans heq2.symm

/-- Base-change specialization of `g2Braiding P_m P_n` along `φ : R →+* F'` sending `v ↦ v'`. -/
theorem mapMat_g2Braiding_fundPow {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (m : ℕ) :
    ∀ n : ℕ,
      mapMat φ (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n))
        ((g2Braiding_fundPow_laurent hv hv2 m n).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
        g2Braiding (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)
  | 0 => by
      have hL : (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 0) :
          (g2FundPowIdx m × Unit → F) →ₗ[F] (Unit × g2FundPowIdx m → F)) = swapLin :=
        g2Braiding_trivial_right _
      have hR : (g2Braiding (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' 0) :
          (g2FundPowIdx m × Unit → F') →ₗ[F'] (Unit × g2FundPowIdx m → F')) = swapLin :=
        g2Braiding_trivial_right _
      exact (mapMat_congr φ _ (hasMatEntries_swapLin R) hL).trans
        ((mapMat_swapLin φ).trans hR.symm)
  | n + 1 => by
      have hn := mapMat_g2Braiding_fundPow φ hv hv2 hv' hv2' hvR hvInvR hφ m n
      have hmf := mapMat_g2Braiding_fundPow_fund φ hv hv2 hv' hv2' hvR hvInvR hφ m
      have heq1 : (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 (n + 1)) :
          (g2FundPowIdx m × (g2FundPowIdx n × Fin 7) → F) →ₗ[F]
            ((g2FundPowIdx n × Fin 7) × g2FundPowIdx m → F)) =
          assocLinInv ∘ₗ
          kronMap LinearMap.id (g2Braiding (g2FundPow v hv hv2 m) (g2FundMod v hv hv2))
          ∘ₗ assocLin ∘ₗ
          kronMap (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)) LinearMap.id
          ∘ₗ assocLinInv :=
        g2Braiding_tensor_right (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
          (g2FundMod v hv hv2)
      have heq2 : (g2Braiding (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' (n + 1)) :
          (g2FundPowIdx m × (g2FundPowIdx n × Fin 7) → F') →ₗ[F']
            ((g2FundPowIdx n × Fin 7) × g2FundPowIdx m → F')) =
          assocLinInv ∘ₗ
          kronMap LinearMap.id (g2Braiding (g2FundPow v' hv' hv2' m) (g2FundMod v' hv' hv2'))
          ∘ₗ assocLin ∘ₗ
          kronMap (g2Braiding (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)) LinearMap.id
          ∘ₗ assocLinInv :=
        g2Braiding_tensor_right (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)
          (g2FundMod v' hv' hv2')
      exact (mapMat_braid_step_right φ hn hmf _ heq1).trans heq2.symm

/-- Base-change specialization of `g2BraidingInv P_m P_n` along `φ : R →+* F'` with `v ↦ v'`. -/
theorem mapMat_g2BraidingInv_fundPow {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (m n : ℕ) :
    mapMat φ (g2BraidingInv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n))
      ((g2BraidingInv_fundPow_laurent hv hv2 m n).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
      g2BraidingInv (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n) := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  let B : (g2FundPowIdx m × g2FundPowIdx n → F) →ₗ[F]
      (g2FundPowIdx n × g2FundPowIdx m → F) :=
    g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
  let Bi : (g2FundPowIdx n × g2FundPowIdx m → F) →ₗ[F]
      (g2FundPowIdx m × g2FundPowIdx n → F) :=
    g2BraidingInv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)
  let B' : (g2FundPowIdx m × g2FundPowIdx n → F') →ₗ[F']
      (g2FundPowIdx n × g2FundPowIdx m → F') :=
    g2Braiding (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)
  let Bi' : (g2FundPowIdx n × g2FundPowIdx m → F') →ₗ[F']
      (g2FundPowIdx m × g2FundPowIdx n → F') :=
    g2BraidingInv (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)
  have hB : HasMatEntries R B := (g2Braiding_fundPow_laurent hv hv2 m n).of_le hle
  have hBi : HasMatEntries R Bi := (g2BraidingInv_fundPow_laurent hv hv2 m n).of_le hle
  have hB'eq : mapMat φ B hB = B' :=
    mapMat_g2Braiding_fundPow φ hv hv2 hv' hv2' hvR hvInvR hφ m n
  have hBiB' : Bi' ∘ₗ B' = LinearMap.id :=
    g2BraidingInv_comp (g2FundPow v' hv' hv2' m) (g2FundPow v' hv' hv2' n)
  have hmul : B' ∘ₗ mapMat φ Bi hBi = LinearMap.id := by
    have hid : B ∘ₗ Bi = LinearMap.id := g2Braiding_comp_inv _ _
    rw [← hB'eq, ← mapMat_comp φ hB hBi, mapMat_congr φ _ (hasMatEntries_id R) hid, mapMat_id]
  calc mapMat φ Bi hBi
      = (Bi' ∘ₗ B') ∘ₗ mapMat φ Bi hBi := by rw [hBiB', LinearMap.id_comp]
    _ = Bi' ∘ₗ (B' ∘ₗ mapMat φ Bi hBi) := LinearMap.comp_assoc _ _ _
    _ = Bi' := by rw [hmul, LinearMap.comp_id]

/-- Braiding `P_{m + n} → P_{n + m}` obtained by conjugating `g2Braiding P_m P_n` by
`g2SplitHom` and `g2SplitInvHom`. -/
noncomputable def g2BraidingPowHom (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (m n : ℕ) :
    G2ModHom (g2FundPow v hv hv2 (m + n)) (g2FundPow v hv hv2 (n + m)) :=
  (g2SplitInvHom hv hv2 n m).comp <|
    (g2BraidingHom hv (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n)).comp
      (g2SplitHom hv hv2 m n)

end BraidingPowers


end FundPowers

end G2Quantum

end CategoryTheory
