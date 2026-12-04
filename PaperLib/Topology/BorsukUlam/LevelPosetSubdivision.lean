module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Barycentric Level Posets and Chain Subdivision Weights

For a prime `p`, let `C_p := Multiplicative (ZMod p)` act freely on the level poset
`LevelPoset p n := C_p × Fin (n + 1)` with strict level order `(g, i) < (h, j) ↔ i < j`.
Iterating the poset `OrderChain P` of nonempty chains ordered by inclusion produces the `r`-fold
barycentric chain poset `IteratedLevelPoset p n r`, equipped with recursive barycentric vertex
weights `barycentricWeight p n r : IteratedLevelPoset p n r → LevelPoset p n → ℝ` whose chain
diameter shrinks by `(n / (n + 1))^r`. All results are proved under standard Lean axioms.

## Main declarations

* `SmithChain.LevelPoset`, `SmithChain.LevelPoset.le_iff`, `SmithChain.LevelPoset.lt_iff`,
  `SmithChain.isFreeAction_levelPoset`: the prime-cyclic level poset `C_p × Fin (n + 1)`.
* `SmithChain.OrderChain`, `SmithChain.isFreeAction_orderChain`: poset of nonempty chains ordered
  by inclusion, inheriting order-preserving free group actions.
* `SmithChain.IteratedLevelPoset`, `SmithChain.isFreeAction_iteratedLevelPoset`: `r`-fold
  barycentric chain poset of `LevelPoset p n` with free order-preserving `C_p`-action.
* `SmithChain.barycentricWeight`, `SmithChain.barycentricWeight_nonneg`,
  `SmithChain.sum_barycentricWeight`, `SmithChain.isChain_support_barycentricWeight`,
  `SmithChain.barycentricWeight_smul`, `SmithChain.dist_barycentricWeight_le_of_comparable`:
  barycentric vertex coordinates in `LevelPoset p n → ℝ` and chain diameter decay `(n/(n+1))^r`.
-/

public section

universe u

namespace SmithChain

/-! ### Prime-cyclic level poset and poset of nonempty chains -/

/-- The prime-cyclic level poset `C_p × Fin (n + 1)` with strict level ordering
`(g, i) < (h, j) ↔ i < j` and free left-multiplication `C_p`-action. -/
@[ext]
structure LevelPoset (p n : ℕ) where
  /-- Cyclic group coordinate in `Multiplicative (ZMod p)`. -/
  fst : Multiplicative (ZMod p)
  /-- Join level coordinate in `Fin (n + 1)`. -/
  snd : Fin (n + 1)
  deriving DecidableEq

/-- Partial order on `LevelPoset p n` given by `x ≤ y ↔ x = y ∨ x.snd < y.snd`. -/
instance instPartialOrderLevelPoset (p n : ℕ) : PartialOrder (LevelPoset p n) where
  le x y := x = y ∨ x.snd < y.snd
  lt x y := x.snd < y.snd
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := h1.elim (· ▸ h2) fun h ↦ h2.elim (· ▸ Or.inr h) (Or.inr ∘ h.trans)
  lt_iff_le_not_ge _ _ := ⟨fun h ↦ ⟨Or.inr h, by
      rintro (rfl | h')
      exacts [lt_irrefl _ h, lt_asymm h h']⟩,
    fun ⟨h1, h2⟩ ↦ h1.resolve_left fun h ↦ h2 (Or.inl h.symm)⟩
  le_antisymm _ _ h1 h2 :=
    h1.elim id fun h ↦ h2.elim Eq.symm fun h' ↦ False.elim (lt_asymm h h')

/-- Order relation characterization on `LevelPoset p n`. -/
theorem LevelPoset.le_iff {p n : ℕ} {x y : LevelPoset p n} :
    x ≤ y ↔ x = y ∨ x.snd < y.snd :=
  Iff.rfl

/-- Strict order characterization on `LevelPoset p n`. -/
@[simp]
theorem LevelPoset.lt_iff {p n : ℕ} {x y : LevelPoset p n} :
    x < y ↔ x.snd < y.snd :=
  Iff.rfl

/-- Finiteness instance on `LevelPoset p n` when `p` is prime. -/
instance instFintypeLevelPoset (p n : ℕ) [Fact p.Prime] : Fintype (LevelPoset p n) :=
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Fintype.ofEquiv (Multiplicative (ZMod p) × Fin (n + 1))
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun x ↦ (x.fst, x.snd), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Left-multiplication `C_p`-action on `LevelPoset p n`. -/
instance instMulActionLevelPoset (p n : ℕ) :
    MulAction (Multiplicative (ZMod p)) (LevelPoset p n) where
  smul g x := ⟨g * x.fst, x.snd⟩
  one_smul x := by cases x; simp [HSMul.hSMul]
  mul_smul _ _ x := by cases x; simp [HSMul.hSMul, mul_assoc]

/-- First coordinate under `C_p`-action on `LevelPoset p n`. -/
@[simp]
theorem LevelPoset.smul_fst {p n : ℕ} (g : Multiplicative (ZMod p)) (x : LevelPoset p n) :
    (g • x).fst = g * x.fst :=
  rfl

/-- Second coordinate under `C_p`-action on `LevelPoset p n`. -/
@[simp]
theorem LevelPoset.smul_snd {p n : ℕ} (g : Multiplicative (ZMod p)) (x : LevelPoset p n) :
    (g • x).snd = x.snd :=
  rfl

/-- Order covariance of the `C_p`-action on `LevelPoset p n`. -/
instance instCovariantLELevelPoset (p n : ℕ) :
    CovariantClass (Multiplicative (ZMod p)) (LevelPoset p n) (· • ·) (· ≤ ·) where
  elim g _ _ h := h.imp (congrArg (g • ·)) id

/-- The `C_p`-action on `LevelPoset p n` is free. -/
theorem isFreeAction_levelPoset (p n : ℕ) :
    IsFreeAction (Multiplicative (ZMod p)) (LevelPoset p n) :=
  fun _ _ h ↦ by simpa using mul_eq_right.mp (congrArg LevelPoset.fst h)

/-- Poset of nonempty chains in a partially ordered set `P`, ordered by inclusion. -/
@[ext]
structure OrderChain (P : Type u) [PartialOrder P] where
  /-- Underlying nonempty finite set of vertices. -/
  val : Finset P
  /-- Nonemptiness of the chain. -/
  nonempty : val.Nonempty
  /-- Total comparability of elements in the chain. -/
  isChain : IsChain (· ≤ ·) (val : Set P)

/-- Partial order on `OrderChain P` induced by finset inclusion. -/
instance instPartialOrderOrderChain (P : Type u) [PartialOrder P] :
    PartialOrder (OrderChain P) :=
  PartialOrder.lift OrderChain.val (fun _ _ ↦ OrderChain.ext)

/-- Inclusion characterization of `OrderChain` ordering. -/
@[simp]
theorem OrderChain.le_iff {P : Type u} [PartialOrder P] {c₁ c₂ : OrderChain P} :
    c₁ ≤ c₂ ↔ c₁.val ⊆ c₂.val :=
  Iff.rfl

/-- Decidable equality on `OrderChain P`. -/
instance instDecidableEqOrderChain (P : Type u) [PartialOrder P] [DecidableEq P] :
    DecidableEq (OrderChain P) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.val = c₂.val) ⟨OrderChain.ext, congrArg OrderChain.val⟩

/-- Finiteness instance on `OrderChain P` for finite `P`. -/
noncomputable instance instFintypeOrderChain (P : Type u) [PartialOrder P] [Fintype P] :
    Fintype (OrderChain P) := by
  classical
  exact Fintype.ofEquiv { s : Finset P // s.Nonempty ∧ IsChain (· ≤ ·) (s : Set P) }
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun c ↦ ⟨c.val, c.nonempty, c.isChain⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- Induced order-preserving `G`-action on `OrderChain P`. -/
instance instMulActionOrderChain (G : Type*) (P : Type u) [Monoid G] [PartialOrder P]
    [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    MulAction G (OrderChain P) where
  smul g c := ⟨c.val.image (g • ·), c.nonempty.image _, fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y₀, hy₀, rfl⟩
    exact (c.isChain (Finset.mem_coe.mpr hx₀) (Finset.mem_coe.mpr hy₀)
      (fun h ↦ hxy (congrArg (g • ·) h))).imp
      (CovariantClass.elim g) (CovariantClass.elim g)⟩
  one_smul c := OrderChain.ext <| by change c.val.image ((1 : G) • ·) = c.val; ext; simp
  mul_smul g₁ g₂ c := OrderChain.ext <| by
    change c.val.image ((g₁ * g₂) • ·) = (c.val.image (g₂ • ·)).image (g₁ • ·)
    rw [Finset.image_image]
    congr 1
    ext x
    exact mul_smul g₁ g₂ x

/-- Underlying vertex finset under group action on `OrderChain P`. -/
@[simp]
theorem OrderChain.smul_val {G : Type*} {P : Type u} [Monoid G] [PartialOrder P] [DecidableEq P]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) (c : OrderChain P) :
    (g • c).val = c.val.image (g • ·) :=
  rfl

/-- Order covariance of the induced action on `OrderChain P`. -/
instance instCovariantLEOrderChain (G : Type*) (P : Type u) [Monoid G] [PartialOrder P]
    [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    CovariantClass G (OrderChain P) (· • ·) (· ≤ ·) where
  elim _ _ _ h := Finset.image_subset_image h

/-- The induced action on `OrderChain P` is free whenever the action on `P` is free and
order-preserving. -/
theorem isFreeAction_orderChain {G : Type*} {P : Type u} [Monoid G] [PartialOrder P]
    [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    (hFree : IsFreeAction G P) : IsFreeAction G (OrderChain P) := by
  classical
  have hmin : ∀ {s : Finset P}, s.Nonempty → IsChain (· ≤ ·) (s : Set P) →
      ∃ x₀ ∈ s, ∀ y ∈ s, x₀ ≤ y := fun {s} hne hc ↦ by
    induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hne)
    | insert a s _ ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs
        · exact ⟨a, Finset.mem_singleton_self a, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]⟩
        · obtain ⟨m, hm, hm_le⟩ := ih hs (hc.mono (by simp))
          rcases (if h : a = m then h ▸ Or.inl le_rfl else
              hc (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm) h) with ham | hma
          · exact ⟨a, Finset.mem_insert_self a s, fun y hy ↦ (Finset.mem_insert.mp hy).elim
              (· ▸ le_rfl) fun hy' ↦ ham.trans (hm_le y hy')⟩
          · exact ⟨m, Finset.mem_insert_of_mem hm, fun y hy ↦ (Finset.mem_insert.mp hy).elim
              (· ▸ hma) (hm_le y)⟩
  intro g c hgc
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hmin c.nonempty c.isChain
  have hle1 : x₀ ≤ g • x₀ := hx₀_min _ (hgc ▸ Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩)
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (show x₀ ∈ (g • c).val from hgc.symm ▸ hx₀)
  have hle2 : g • x₀ ≤ x₀ := by
    have hsmul := @CovariantClass.elim G P (· • ·) (· ≤ ·) _ g _ _ (hx₀_min y hy)
    change g • x₀ ≤ g • y at hsmul
    rwa [hy_eq] at hsmul
  exact hFree (le_antisymm hle2 hle1)

/-! ### Iterated barycentric chain posets and weights -/

/-- Recursive carrier bundle supporting the iterated chain poset tower `IteratedLevelPoset`. -/
protected structure IterPosetLayer (p : ℕ) where
  /-- Carrier type at the current subdivision depth. -/
  Carrier : Type
  /-- Partial order on the carrier. -/
  [ord : PartialOrder Carrier]
  /-- Decidable equality on the carrier. -/
  [dec : DecidableEq Carrier]
  /-- Finiteness of the carrier. -/
  [fin : Fintype Carrier]
  /-- Order-preserving cyclic group action on the carrier. -/
  [act : MulAction (Multiplicative (ZMod p)) Carrier]
  /-- Covariance of the cyclic group action with the partial order. -/
  [cov : CovariantClass (Multiplicative (ZMod p)) Carrier (· • ·) (· ≤ ·)]
  /-- Freeness of the cyclic group action. -/
  free : IsFreeAction (Multiplicative (ZMod p)) Carrier

/-- Recursive construction of the `r`-fold iterated chain poset layer of `LevelPoset p n`. -/
@[expose]
protected noncomputable def iterPosetLayer (p n : ℕ) [Fact p.Prime] :
    ℕ → SmithChain.IterPosetLayer p
  | 0 => { Carrier := LevelPoset p n, free := isFreeAction_levelPoset p n }
  | r + 1 =>
      let L := SmithChain.iterPosetLayer p n r
      let _ := L.ord
      let _ := L.dec
      let _ := L.fin
      let _ := L.act
      let _ := L.cov
      { Carrier := OrderChain L.Carrier
        free := isFreeAction_orderChain L.free }

/-- The `r`-fold iterated poset of nonempty chains of `LevelPoset p n`. -/
noncomputable abbrev IteratedLevelPoset (p n r : ℕ) [Fact p.Prime] : Type :=
  (SmithChain.iterPosetLayer p n r).Carrier

/-- Partial order on `IteratedLevelPoset p n r`. -/
noncomputable instance instPartialOrderIteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    PartialOrder (IteratedLevelPoset p n r) :=
  (SmithChain.iterPosetLayer p n r).ord

/-- Decidable equality on `IteratedLevelPoset p n r`. -/
noncomputable instance instDecidableEqIteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    DecidableEq (IteratedLevelPoset p n r) :=
  (SmithChain.iterPosetLayer p n r).dec

/-- Finiteness instance on `IteratedLevelPoset p n r`. -/
noncomputable instance instFintypeIteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    Fintype (IteratedLevelPoset p n r) :=
  (SmithChain.iterPosetLayer p n r).fin

/-- Order-preserving `C_p`-action on `IteratedLevelPoset p n r`. -/
noncomputable instance instMulActionIteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    MulAction (Multiplicative (ZMod p)) (IteratedLevelPoset p n r) :=
  (SmithChain.iterPosetLayer p n r).act

/-- Order covariance of the `C_p`-action on `IteratedLevelPoset p n r`. -/
instance instCovariantLEIteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    CovariantClass (Multiplicative (ZMod p)) (IteratedLevelPoset p n r) (· • ·) (· ≤ ·) :=
  (SmithChain.iterPosetLayer p n r).cov

/-- Freeness of the `C_p`-action on `IteratedLevelPoset p n r`. -/
theorem isFreeAction_iteratedLevelPoset (p n r : ℕ) [Fact p.Prime] :
    IsFreeAction (Multiplicative (ZMod p)) (IteratedLevelPoset p n r) :=
  (SmithChain.iterPosetLayer p n r).free

private lemma iterPoset_chain_card_le (p n r : ℕ) [Fact p.Prime]
    (s : Finset (IteratedLevelPoset p n r))
    (hs : IsChain (· ≤ ·) (s : Set (IteratedLevelPoset p n r))) : s.card ≤ n + 1 := by
  induction r with
  | zero =>
      change Finset (LevelPoset p n) at s
      change IsChain (· ≤ ·) (s : Set (LevelPoset p n)) at hs
      refine (Finset.card_le_card_of_injOn LevelPoset.snd (fun _ _ ↦ Finset.mem_univ _)
        fun x hx y hy hxy ↦ by_contra fun hne ↦ by
          rcases hs hx hy hne with (heq | hlt) | (heq | hlt)
          exacts [hne heq, hlt.ne hxy, hne heq.symm, hlt.ne hxy.symm]).trans (by simp)
  | succ r ih =>
      change Finset (OrderChain (IteratedLevelPoset p n r)) at s
      change IsChain (· ≤ ·) (s : Set (OrderChain (IteratedLevelPoset p n r))) at hs
      refine (Finset.card_le_card_of_injOn
        (fun c : OrderChain (IteratedLevelPoset p n r) ↦ c.val.card)
        (fun c _ ↦ Finset.mem_Icc.mpr ⟨c.nonempty.card_pos, ih c.val c.isChain⟩)
        fun x hx y hy hxy ↦ by_contra fun hne ↦ by
          rcases hs hx hy hne with hle | hle
          exacts [(Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h ↦ hne (OrderChain.ext h)⟩)).ne hxy,
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hle, fun h ↦ hne (OrderChain.ext h.symm)⟩)).ne hxy.symm]).trans (by simp)

private abbrev rSmul {p n : ℕ} (g : Multiplicative (ZMod p)) (x : LevelPoset p n → ℝ) :
    LevelPoset p n → ℝ :=
  fun v ↦ x (g⁻¹ • v)

private lemma exists_pos_of_sum_pos' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hle
  linarith [Finset.sum_nonpos hle]

private noncomputable def iterPhi (p n : ℕ) [Fact p.Prime] :
    (r : ℕ) → IteratedLevelPoset p n r → (LevelPoset p n → ℝ)
  | 0, v =>
      let v' : LevelPoset p n := v
      fun w ↦ if w = v' then 1 else 0
  | r + 1, s => (s.val.card : ℝ)⁻¹ • ∑ u ∈ s.val, iterPhi p n r u

private lemma iterPhi_props (p n r : ℕ) [Fact p.Prime] (u : IteratedLevelPoset p n r) :
    (∀ v, 0 ≤ iterPhi p n r u v) ∧ (∑ v, iterPhi p n r u v = 1) := by
  induction r with
  | zero =>
      exact ⟨fun v ↦ by dsimp only [iterPhi]; split_ifs <;> norm_num, by
        let u' : LevelPoset p n := u
        change (∑ v : LevelPoset p n, if v = u' then (1 : ℝ) else 0) = 1
        simp⟩
  | succ r ih =>
      change OrderChain (IteratedLevelPoset p n r) at u
      have hc : (0 : ℝ) < (u.val.card : ℝ) := Nat.cast_pos.mpr u.nonempty.card_pos
      refine ⟨fun v ↦ ?_, ?_⟩
      · simp only [iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun x _ ↦ (ih x).1 v)
      · simp only [iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [(ih _).2, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hc.ne'

private lemma iterPhi_chain_supp (p n r : ℕ) [Fact p.Prime]
    (c : Finset (IteratedLevelPoset p n r))
    (hc : IsChain (· ≤ ·) (c : Set (IteratedLevelPoset p n r))) :
    IsChain (· ≤ ·) { v : LevelPoset p n | ∃ u ∈ c, 0 < iterPhi p n r u v } := by
  induction r with
  | zero =>
      rintro v₁ ⟨u₁, hu₁, h1⟩ v₂ ⟨u₂, hu₂, h2⟩ hne
      dsimp only [iterPhi] at h1 h2
      split_ifs at h1 with heq1 <;> [subst heq1; norm_num at h1]
      split_ifs at h2 with heq2 <;> [subst heq2; norm_num at h2]
      exact hc hu₁ hu₂ hne
  | succ r ih =>
      rintro v₁ ⟨s₁, hs₁, h1⟩ v₂ ⟨s₂, hs₂, h2⟩ hne
      simp only [iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h1 h2
      obtain ⟨u₁, hu₁, h1'⟩ := exists_pos_of_sum_pos' s₁.val
        (pos_of_mul_pos_right h1 (inv_nonneg.mpr (Nat.cast_nonneg _)))
      obtain ⟨u₂, hu₂, h2'⟩ := exists_pos_of_sum_pos' s₂.val
        (pos_of_mul_pos_right h2 (inv_nonneg.mpr (Nat.cast_nonneg _)))
      rcases (if h : s₁ = s₂ then h ▸ Or.inl le_rfl else hc hs₁ hs₂ h) with hs₁₂ | hs₂₁
      exacts [ih s₂.val s₂.isChain ⟨u₁, hs₁₂ hu₁, h1'⟩ ⟨u₂, hu₂, h2'⟩ hne,
        ih s₁.val s₁.isChain ⟨u₁, hu₁, h1'⟩ ⟨u₂, hs₂₁ hu₂, h2'⟩ hne]

private lemma iterPhi_smul (p n r : ℕ) [Fact p.Prime] (g : Multiplicative (ZMod p))
    (u : IteratedLevelPoset p n r) : iterPhi p n r (g • u) = rSmul g (iterPhi p n r u) := by
  induction r with
  | zero =>
      ext v
      let u' : LevelPoset p n := u
      change (if v = g • u' then (1 : ℝ) else 0) = if g⁻¹ • v = u' then 1 else 0
      simp [show (v = g • u') ↔ (g⁻¹ • v = u') from
        ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩]
  | succ r ih =>
      change OrderChain (IteratedLevelPoset p n r) at u
      have hinj : Function.Injective (fun x : IteratedLevelPoset p n r ↦ g • x) :=
        fun _ _ h ↦ by simpa using congrArg (g⁻¹ • ·) h
      ext v
      simp only [iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      change ((u.val.image (g • ·)).card : ℝ)⁻¹ * ∑ x ∈ u.val.image (g • ·), iterPhi p n r x v = _
      rw [Finset.card_image_of_injective u.val hinj, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ congrFun (ih x) v

private lemma iterPhi_chain_dist_le (p n r : ℕ) [Fact p.Prime]
    (c : Finset (IteratedLevelPoset p n r))
    (hc : IsChain (· ≤ ·) (c : Set (IteratedLevelPoset p n r)))
    {u v : IteratedLevelPoset p n r} (hu : u ∈ c) (hv : v ∈ c) :
    dist (iterPhi p n r u) (iterPhi p n r v) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ r := by
  induction r with
  | zero =>
      rw [pow_zero, dist_pi_le_iff zero_le_one]
      intro w
      dsimp only [iterPhi]
      rw [Real.dist_eq]
      split_ifs <;> norm_num
  | succ r ih =>
      suffices hmono : ∀ (s₁ s₂ : OrderChain (IteratedLevelPoset p n r)), s₁ ≤ s₂ →
          ∀ w : LevelPoset p n, |iterPhi p n (r + 1) s₁ w - iterPhi p n (r + 1) s₂ w| ≤
            ((n : ℝ) / ((n : ℝ) + 1)) ^ (r + 1) by
        rw [dist_pi_le_iff (by positivity)]
        intro w
        rw [Real.dist_eq]
        rcases (if h : u = v then h ▸ Or.inl le_rfl else hc hu hv h) with h | h
        exacts [hmono u v h w, by rw [abs_sub_comm]; exact hmono v u h w]
      intro s₁ s₂ hsub w
      let j : ℕ := s₁.val.card
      let k : ℕ := s₂.val.card
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr s₁.nonempty.card_pos
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr s₂.nonempty.card_pos
      let x₀ : ℝ := iterPhi p n (r + 1) s₁ w
      let D : ℝ := ((n : ℝ) / ((n : ℝ) + 1)) ^ r
      have hx₀ : x₀ = (j : ℝ)⁻¹ * ∑ a ∈ s₁.val, iterPhi p n r a w := by
        simp only [x₀, iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, j]
      have havg : ∀ {s : Finset (IteratedLevelPoset p n r)} (z : ℝ), (s.card : ℝ) ≠ 0 →
          (s.card : ℝ)⁻¹ * ∑ _ ∈ s, z = z := fun z hs ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      have hdiff : x₀ - iterPhi p n (r + 1) s₂ w =
          (k : ℝ)⁻¹ * ∑ y ∈ s₂.val \ s₁.val, (x₀ - iterPhi p n r y w) := by
        have hs₁_0 : ∑ y ∈ s₁.val, (x₀ - iterPhi p n r y w) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hx₀, ← mul_assoc,
            mul_inv_cancel₀ hj_pos.ne', one_mul, sub_self]
        rw [show iterPhi p n (r + 1) s₂ w = (k : ℝ)⁻¹ * ∑ a ∈ s₂.val, iterPhi p n r a w by
          simp only [iterPhi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, k]]
        nth_rw 1 [← havg x₀ hk_pos.ne']
        rw [← mul_sub, ← Finset.sum_sub_distrib,
          ← Finset.sum_sdiff (show s₁.val ⊆ s₂.val from hsub)
            (f := fun y ↦ x₀ - iterPhi p n r y w), hs₁_0, add_zero]
      rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      calc (k : ℝ)⁻¹ * |∑ y ∈ s₂.val \ s₁.val, (x₀ - iterPhi p n r y w)|
          ≤ (k : ℝ)⁻¹ * ∑ _ ∈ s₂.val \ s₁.val, D := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y hy ↦ ?_
            have hpt : iterPhi p n r y w = (j : ℝ)⁻¹ * ∑ _ ∈ s₁.val, iterPhi p n r y w :=
              (havg (iterPhi p n r y w) hj_pos.ne').symm
            rw [hx₀]
            nth_rw 1 [hpt]
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr hj_pos.le)]
            calc (j : ℝ)⁻¹ * |∑ a ∈ s₁.val, (iterPhi p n r a w - iterPhi p n r y w)|
                ≤ (j : ℝ)⁻¹ * ∑ a ∈ s₁.val, |iterPhi p n r a w - iterPhi p n r y w| := by
                  gcongr; exact Finset.abs_sum_le_sum_abs _ _
              _ ≤ (j : ℝ)⁻¹ * ∑ _ ∈ s₁.val, D := by
                  gcongr with a ha
                  rw [← Real.dist_eq]
                  exact (dist_le_pi_dist _ _ w).trans
                    (ih s₂.val s₂.isChain (hsub ha) (Finset.sdiff_subset hy))
              _ = D := havg D hj_pos.ne'
        _ = ((k - j : ℕ) : ℝ) * (k : ℝ)⁻¹ * D := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, nsmul_eq_mul]
            ring
        _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * D := mul_le_mul_of_nonneg_right (by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hk_pos (by positivity)]
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast s₁.nonempty.card_pos
            have h1 : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
              rw [Nat.cast_sub (Finset.card_le_card hsub)]
              linarith
            have hk_real : (k : ℝ) ≤ (n : ℝ) + 1 := by
              exact_mod_cast iterPoset_chain_card_le p n r s₂.val s₂.isChain
            nlinarith) (pow_nonneg (by positivity) r)
        _ = ((n : ℝ) / ((n : ℝ) + 1)) ^ (r + 1) := by dsimp only [D]; rw [pow_succ']

/-- Recursive barycentric vertex weight `IteratedLevelPoset p n r → LevelPoset p n → ℝ`. -/
noncomputable def barycentricWeight (p n r : ℕ) [Fact p.Prime]
    (u : IteratedLevelPoset p n r) (v : LevelPoset p n) : ℝ :=
  iterPhi p n r u v

/-- Every barycentric weight is nonnegative. -/
theorem barycentricWeight_nonneg {p n r : ℕ} [Fact p.Prime]
    (u : IteratedLevelPoset p n r) (v : LevelPoset p n) :
    0 ≤ barycentricWeight p n r u v :=
  (iterPhi_props p n r u).1 v

/-- The barycentric weights of every vertex in `IteratedLevelPoset p n r` sum to `1`. -/
theorem sum_barycentricWeight {p n r : ℕ} [Fact p.Prime] (u : IteratedLevelPoset p n r) :
    ∑ v : LevelPoset p n, barycentricWeight p n r u v = 1 :=
  (iterPhi_props p n r u).2

/-- The positive support of `barycentricWeight p n r u` is a chain in `LevelPoset p n`. -/
theorem isChain_support_barycentricWeight {p n r : ℕ} [Fact p.Prime]
    (u : IteratedLevelPoset p n r) :
    IsChain (· ≤ ·) { v : LevelPoset p n | 0 < barycentricWeight p n r u v } := by
  simpa only [barycentricWeight, Finset.mem_singleton, exists_eq_left] using
    iterPhi_chain_supp p n r {u} (by simp)

/-- Equivariance of barycentric weights under the `C_p`-action. -/
@[simp]
theorem barycentricWeight_smul {p n r : ℕ} [Fact p.Prime] (g : Multiplicative (ZMod p))
    (u : IteratedLevelPoset p n r) (v : LevelPoset p n) :
    barycentricWeight p n r (g • u) v = barycentricWeight p n r u (g⁻¹ • v) :=
  congrFun (iterPhi_smul p n r g u) v

/-- Two comparable vertices of `IteratedLevelPoset p n r` have `ℓ^∞`-distance at most
`(n / (n + 1))^r` in `LevelPoset p n → ℝ`. -/
theorem dist_barycentricWeight_le_of_comparable {p n r : ℕ} [Fact p.Prime]
    {u v : IteratedLevelPoset p n r} (huv : u ≤ v ∨ v ≤ u) :
    dist (barycentricWeight p n r u) (barycentricWeight p n r v) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) ^ r := by
  have hchain : IsChain (· ≤ ·) (({u, v} : Finset (IteratedLevelPoset p n r)) :
      Set (IteratedLevelPoset p n r)) := fun a ha b hb _ ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [Or.inl le_rfl, huv, huv.symm, Or.inl le_rfl]
  exact iterPhi_chain_dist_le p n r {u, v} hchain
    (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

end SmithChain
