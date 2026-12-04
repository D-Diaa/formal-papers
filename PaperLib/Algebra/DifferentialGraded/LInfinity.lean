module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.Algebra.Ring.NegOnePow

import Mathlib.Algebra.BigOperators.Fin

/-!
# Shifted $L_\infty[1]$-Algebras, Koszul Signs, and $(p, q)$-Shuffles

This module formalizes graded Koszul permutation signs, $(p, q)$-shuffles, and shifted
$L_\infty[1]$-algebras (Lada--Stasheff 1993; Voronov 2005) over an arbitrary commutative ring `R`.

## Main declarations

* `LInfinity.koszulPermSign`, `LInfinity.koszulPermSign_mul`,
  `LInfinity.koszulPermSign_swap_castSucc_succ`, `LInfinity.koszul_symm_of_adjacent_swap`.
* `LInfinity.IsShuffle`, `LInfinity.shuffles`, `LInfinity.shuffleOfFinset`,
  `LInfinity.sum_shuffles_eq_powersetCard`, `LInfinity.card_shuffles`.
* `LInfinity.jacobiSummand`, `LInfinity.Algebra`, `LInfinity.liftMultilinear`,
  `LInfinity.Algebra.sq_zero_op_one`, `LInfinity.Algebra.ofHomogeneous`,
  `LInfinity.Subalgebra`, `LInfinity.StrictHom`, `LInfinity.StrictHom.rangeSubalgebra`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

/-! ### 1. Graded Koszul permutation signs and $(p, q)$-shuffles -/

section KoszulSignsAndShuffles

/-- Graded Koszul permutation sign $\varepsilon(\sigma; d) \in \mathbb{Z}^\times$. -/
def koszulPermSign {k : ℕ} (d : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) : ℤˣ :=
  ∏ p : Fin k, ∏ q : Fin k,
    if p < q ∧ σ q < σ p then (d (σ p) * d (σ q)).negOnePow else 1

theorem koszulPermSign_def {k : ℕ} (d : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    koszulPermSign d σ = ∏ p : Fin k, ∏ q : Fin k,
      if p < q ∧ σ q < σ p then (d (σ p) * d (σ q)).negOnePow else 1 := by rfl

@[simp]
theorem koszulPermSign_one {k : ℕ} (d : Fin k → ℤ) : koszulPermSign d 1 = 1 :=
  Finset.prod_eq_one fun p _ ↦ Finset.prod_eq_one fun _ _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans h.1 h.2) (lt_irrefl p)

@[simp]
theorem koszulPermSign_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    koszulPermSign (fun _ : Fin k ↦ (0 : ℤ)) σ = 1 := by simp [koszulPermSign]

/-- Twisted cocycle law $\varepsilon(\sigma \tau; d) = \varepsilon(\sigma; d) \varepsilon(\tau;
d \circ \sigma)$. -/
theorem koszulPermSign_mul {k : ℕ} (d : Fin k → ℤ) (σ τ : Equiv.Perm (Fin k)) :
    koszulPermSign d (σ * τ) = koszulPermSign d σ * koszulPermSign (d ∘ σ) τ := by
  let ε : Fin k → Fin k → ℤˣ := fun p q ↦ (d (σ (τ p)) * d (σ (τ q))).negOnePow
  let g : Fin k → Fin k → ℤˣ := fun p q ↦
    if τ p < τ q ∧ σ (τ q) < σ (τ p) then ε p q else 1
  have hσ : koszulPermSign d σ = ∏ p : Fin k, ∏ q : Fin k, g p q :=
    (Equiv.prod_comp τ fun a ↦ ∏ b,
      if a < b ∧ σ b < σ a then (d (σ a) * d (σ b)).negOnePow else 1).symm.trans
      (Finset.prod_congr rfl fun p _ ↦ (Equiv.prod_comp τ fun b ↦
        if τ p < b ∧ σ b < σ (τ p) then (d (σ (τ p)) * d (σ b)).negOnePow else 1).symm)
  have h1 : (∏ p : Fin k, ∏ q : Fin k, g p q) =
      (∏ p : Fin k, ∏ q : Fin k, if p < q then g p q else 1) *
      (∏ p : Fin k, ∏ q : Fin k, if q < p then g p q else 1) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [g, hpq, asymm hpq]
    · simp [g]
    · simp [g, not_lt.mpr hqp.le, hqp]
  rw [hσ, h1, Finset.prod_comm (f := fun p q ↦ if q < p then g p q else 1)]
  simp only [koszulPermSign, Equiv.Perm.coe_mul, Function.comp_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
  rcases lt_or_ge p q with hpq | hqp
  · have hsymm : ε q p = ε p q := by simp [ε, mul_comm]
    rcases lt_or_gt_of_ne (τ.injective.ne hpq.ne) with hτ | hτ <;>
      rcases lt_or_gt_of_ne (σ.injective.ne (τ.injective.ne hpq.ne)) with hσ' | hσ' <;>
      simp [g, hpq, hτ, asymm hτ, hσ', asymm hσ', ε, hsymm]
  · simp [g, not_lt.mpr hqp]

/-- Koszul sign of swapping adjacent indices `i.castSucc` and `i.succ`. -/
theorem koszulPermSign_swap_castSucc_succ {k : ℕ} (d : Fin (k + 2) → ℤ) (i : Fin (k + 1)) :
    koszulPermSign d (Equiv.swap i.castSucc i.succ) = (d i.castSucc * d i.succ).negOnePow := by
  let τ := Equiv.swap i.castSucc i.succ
  have huniq : ∀ p q : Fin (k + 2), (p < q ∧ τ q < τ p) ↔ p = i.castSucc ∧ q = i.succ := by
    intro p q
    have hval : ∀ x : Fin (k + 2), (τ x).1 =
        if x.1 = i.1 then i.1 + 1 else if x.1 = i.1 + 1 then i.1 else x.1 := fun x ↦ by
      by_cases h1 : x = i.castSucc; · subst h1; simp [τ]
      by_cases h2 : x = i.succ; · subst h2; simp [τ]
      simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.ext_iff] at h1 h2 ⊢; simp [h1, h2]
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hval]; split_ifs <;> omega
  simp only [koszulPermSign]
  rw [Finset.prod_eq_single i.castSucc (fun _ _ hp ↦ Finset.prod_eq_one fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd ((huniq _ _).mp h).1 hp) (by simp),
    Finset.prod_eq_single i.succ (fun _ _ hq ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ((huniq _ _).mp h).2 hq) (by simp)]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ((huniq _ _).mpr ⟨rfl, rfl⟩) h]
  change (d (τ i.castSucc) * d (τ i.succ)).negOnePow = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

private lemma perm_induction_adjacent {k : ℕ} {P : Equiv.Perm (Fin (k + 2)) → Prop}
    (hone : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ i : Fin (k + 1), P (Equiv.swap i.castSucc i.succ)) (σ : Equiv.Perm (Fin (k + 2))) :
    P σ := by
  have hswap : ∀ m : ℕ, ∀ a b : Fin (k + 2), a < b → b.1 - a.1 = m → P (Equiv.swap a b) := by
    intro m; induction m with
    | zero => intro a b hab _; simp only [Fin.lt_def] at hab; omega
    | succ m ih =>
      intro a b hab hm; simp only [Fin.lt_def] at hab
      by_cases hm0 : m = 0
      · subst hm0; let i : Fin (k + 1) := ⟨a.1, by omega⟩
        rw [show a = i.castSucc from Fin.ext rfl,
          show b = i.succ from Fin.ext (by simp [i]; omega)]; exact hadj i
      · let j : Fin (k + 1) := ⟨b.1 - 1, by omega⟩
        have hj : a < j.castSucc := by simp [Fin.lt_def, j]; omega
        have hb : j.succ = b := Fin.ext (by simp [j]; omega)
        have hconj : Equiv.swap a b = Equiv.swap j.castSucc j.succ *
            (Equiv.swap a j.castSucc * Equiv.swap j.castSucc j.succ) := by
          rw [← hb]; ext x
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
          have : a ≠ j.castSucc := hj.ne
          have : a ≠ j.succ := (hj.trans Fin.castSucc_lt_succ).ne
          have : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
          split_ifs <;> simp_all [Fin.ext_iff]
        rw [hconj]
        exact hmul _ _ (hadj j) (hmul _ _ (ih a j.castSucc hj (by simp [j]; omega)) (hadj j))
  refine Equiv.Perm.swap_induction_on σ hone fun _ x y hxy hf ↦ ?_
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hmul _ _ (hswap (y.1 - x.1) x y hlt rfl) hf
  · rw [Equiv.swap_comm]; exact hmul _ _ (hswap (x.1 - y.1) y x hgt rfl) hf

/-- Adjacent-transposition principle for Koszul symmetry. -/
theorem koszul_symm_of_adjacent_swap {M : Type*} [AddCommGroup M] {L : ℤ → Type*} :
    ∀ {k : ℕ} (F : ∀ d : Fin k → ℤ, (∀ r, L (d r)) → M),
      (∀ (d : Fin k → ℤ) (x : ∀ r, L (d r)) (i j : Fin k), j.1 = i.1 + 1 →
        F (d ∘ Equiv.swap i j) (fun r ↦ x (Equiv.swap i j r)) =
          (d i * d j).negOnePow • F d x) →
      ∀ (d : Fin k → ℤ) (x : ∀ r, L (d r)) (σ : Equiv.Perm (Fin k)),
        F (d ∘ σ) (fun r ↦ x (σ r)) = koszulPermSign d σ • F d x
  | 0, _, _, _, _, σ => by rw [Subsingleton.elim σ 1]; simp
  | 1, _, _, _, _, σ => by rw [Subsingleton.elim σ 1]; simp
  | _ + 2, F, hadj, d, x, σ => by
    refine perm_induction_adjacent (P := fun τ ↦ ∀ d' x',
        F (d' ∘ τ) (fun r ↦ x' (τ r)) = koszulPermSign d' τ • F d' x')
      (fun _ _ ↦ by simp) (fun σ₁ σ₂ h₁ h₂ d' x' ↦ ?_) (fun i d' x' ↦ ?_) σ d x
    · change F ((d' ∘ σ₁) ∘ σ₂) (fun r ↦ x' (σ₁ (σ₂ r))) = _
      rw [h₂ (d' ∘ σ₁) (fun r ↦ x' (σ₁ r)), h₁ d' x', smul_smul, mul_comm, ← koszulPermSign_mul]
    · rw [koszulPermSign_swap_castSucc_succ]; exact hadj d' x' i.castSucc i.succ rfl

/-- A permutation $\sigma \in S_{p+q}$ is a **$(p, q)$-shuffle** if it is strictly monotone on the
first $p$ and last $q$ indices. -/
def IsShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
    StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b))

theorem isShuffle_def (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    IsShuffle p q σ = (StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
      StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b))) := by rfl

@[simp]
theorem isShuffle_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsShuffle p q σ ↔ StrictMono (fun a : Fin p ↦ σ (Fin.castAdd q a)) ∧
      StrictMono (fun b : Fin q ↦ σ (Fin.natAdd p b)) := by rw [isShuffle_def]

instance instDecidableIsShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    Decidable (IsShuffle p q σ) :=
  decidable_of_iff
    ((∀ a₁ a₂ : Fin p, a₁ < a₂ → σ (Fin.castAdd q a₁) < σ (Fin.castAdd q a₂)) ∧
      (∀ b₁ b₂ : Fin q, b₁ < b₂ → σ (Fin.natAdd p b₁) < σ (Fin.natAdd p b₂)))
    ⟨fun ⟨h1, h2⟩ ↦ isShuffle_iff.mpr ⟨fun _ _ h ↦ h1 _ _ h, fun _ _ h ↦ h2 _ _ h⟩,
     fun h ↦ let ⟨h1, h2⟩ := isShuffle_iff.mp h; ⟨fun _ _ h' ↦ h1 h', fun _ _ h' ↦ h2 h'⟩⟩

/-- Finite set of all $(p, q)$-shuffles in $S_{p+q}$. -/
def shuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) := Finset.univ.filter (IsShuffle p q)

theorem shuffles_def (p q : ℕ) : shuffles p q = Finset.univ.filter (IsShuffle p q) := by rfl

@[simp]
theorem mem_shuffles {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ shuffles p q ↔ IsShuffle p q σ := by simp [shuffles]

theorem isShuffle_one (p q : ℕ) : IsShuffle p q 1 :=
  ⟨fun _ _ h ↦ Fin.lt_def.2 h, fun _ _ h ↦ Fin.lt_def.2 (Nat.add_lt_add_left h p)⟩

/-- Koszul permutation sign of a $(p, q)$-shuffle decomposes over cross-block inversions. -/
theorem koszulPermSign_of_mem_shuffles {p q : ℕ} (d : Fin (p + q) → ℤ)
    {σ : Equiv.Perm (Fin (p + q))} (hσ : σ ∈ shuffles p q) :
    koszulPermSign d σ = ∏ a : Fin p, ∏ b : Fin q,
      if σ (Fin.natAdd p b) < σ (Fin.castAdd q a)
      then (d (σ (Fin.castAdd q a)) * d (σ (Fin.natAdd p b))).negOnePow else 1 := by
  rw [mem_shuffles] at hσ
  simp only [koszulPermSign_def, Fin.prod_univ_add, Finset.prod_mul_distrib]
  have h1 : ∀ {m : ℕ} {f : Fin m → Fin (p + q)},
      StrictMono f → StrictMono (fun i ↦ σ (f i)) →
      (∏ i : Fin m, ∏ j : Fin m,
        if f i < f j ∧ σ (f j) < σ (f i) then (d (σ (f i)) * d (σ (f j))).negOnePow else 1) = 1 :=
    fun hf hσf ↦ Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hσf (hf.lt_iff_lt.mp h1)).le)
  have hRL : (∏ b : Fin q, ∏ a : Fin p,
      if Fin.natAdd p b < Fin.castAdd q a ∧ σ (Fin.castAdd q a) < σ (Fin.natAdd p b)
      then (d (σ (Fin.natAdd p b)) * d (σ (Fin.castAdd q a))).negOnePow else 1) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦
      by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h1; omega
  rw [h1 (f := Fin.castAdd q) (fun _ _ h ↦ Fin.lt_def.2 h) hσ.1,
    h1 (f := Fin.natAdd p) (fun _ _ h ↦ Fin.lt_def.2 (Nat.add_lt_add_left h p)) hσ.2, hRL,
    one_mul, one_mul, mul_one]
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
  have hlt : Fin.castAdd q a < Fin.natAdd p b := by
    have ha := a.2; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  simp [hlt]

private lemma strictMono_fin_eq_of_image_eq {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hS : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  exact (Finset.orderEmbOfFin_unique hS
      (fun a ↦ Finset.mem_image_of_mem f (Finset.mem_univ a)) hf).trans
    (Finset.orderEmbOfFin_unique hS
      (fun a ↦ him ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)) hg).symm

@[simp]
theorem shuffles_zero_right (p : ℕ) : shuffles p 0 = {1} := by
  ext σ; simp only [mem_shuffles, Finset.mem_singleton]
  exact ⟨fun ⟨h1, _⟩ ↦ Equiv.ext (congrFun (strictMono_fin_eq_of_image_eq
    (fun _ _ h ↦ h1 h) (fun _ _ h ↦ h) (by ext y; simp))), fun h ↦ h ▸ isShuffle_one p 0⟩

/-- Canonical $(p, q)$-shuffle associated to a $p$-element subset `S : Finset (Fin (p + q))`. -/
noncomputable def shuffleOfFinset {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Equiv.Perm (Fin (p + q)) :=
  have hSc : Sᶜ.card = q := by have h1 := Finset.card_compl S; simp at h1; omega
  let f : Fin (p + q) → Fin (p + q) :=
    Fin.addCases (fun a ↦ S.orderEmbOfFin hS a) (fun b ↦ Sᶜ.orderEmbOfFin hSc b)
  have hinj : Function.Injective f := fun x y ↦ by
    refine Fin.addCases (motive := fun x ↦ ∀ y, f x = f y → x = y)
      (fun a ↦ Fin.addCases (fun a' h ↦ ?_) (fun b' h ↦ ?_))
      (fun b ↦ Fin.addCases (fun a' h ↦ ?_) (fun b' h ↦ ?_)) x y
    · simp only [f, Fin.addCases_left, OrderEmbedding.eq_iff_eq] at h; rw [h]
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ Finset.orderEmbOfFin_mem S hS a)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc b'))
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (Finset.orderEmbOfFin_mem S hS a')
        (Finset.mem_compl.mp (h ▸ Finset.orderEmbOfFin_mem Sᶜ hSc b))
    · simp only [f, Fin.addCases_right, OrderEmbedding.eq_iff_eq] at h; rw [h]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

theorem shuffleOfFinset_mem_shuffles {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p) :
    shuffleOfFinset S hS ∈ shuffles p q := by
  rw [mem_shuffles, isShuffle_iff]
  exact ⟨fun _ _ ha ↦ by simp [shuffleOfFinset, Equiv.ofBijective_apply, Fin.addCases_left, ha],
    fun _ _ hb ↦ by simp [shuffleOfFinset, Equiv.ofBijective_apply, Fin.addCases_right, hb]⟩

theorem shuffleOfFinset_castAdd_apply {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p)
    (a : Fin p) : shuffleOfFinset S hS (Fin.castAdd q a) = S.orderEmbOfFin hS a := by
  simp [shuffleOfFinset, Equiv.ofBijective_apply, Fin.addCases_left]

theorem shuffleOfFinset_natAdd_apply {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p)
    (hSc : Sᶜ.card = q) (b : Fin q) :
    shuffleOfFinset S hS (Fin.natAdd p b) = Sᶜ.orderEmbOfFin hSc b := by
  simp [shuffleOfFinset, Equiv.ofBijective_apply, Fin.addCases_right]

private lemma shuffleOfFinset_image_castAdd {p q : ℕ} (S : Finset (Fin (p + q)))
    (hS : S.card = p) :
    Finset.univ.image (fun a : Fin p ↦ shuffleOfFinset S hS (Fin.castAdd q a)) = S := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · rcases Finset.mem_image.mp hy with ⟨a, -, rfl⟩
    rw [shuffleOfFinset_castAdd_apply]; exact Finset.orderEmbOfFin_mem S hS a
  · have hc : (Finset.univ.image (fun a : Fin p ↦ shuffleOfFinset S hS (Fin.castAdd q a))).card =
        p := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦
        Fin.castAdd_injective p q ((shuffleOfFinset S hS).injective h)), Finset.card_fin]
    omega

/-- Every $(p, q)$-shuffle is uniquely determined by the image of its first $p$ indices. -/
theorem shuffle_eq_shuffleOfFinset {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))}
    (hσ : σ ∈ shuffles p q) :
    let S := Finset.univ.image (fun a : Fin p ↦ σ (Fin.castAdd q a))
    have hS : S.card = p := by
      simpa [S] using Finset.card_image_of_injective Finset.univ
        (fun a b h ↦ Fin.castAdd_injective p q (σ.injective h))
    σ = shuffleOfFinset S hS := by
  intro S hS; have hσ_mem := mem_shuffles.mp (shuffleOfFinset_mem_shuffles S hS)
  rw [mem_shuffles] at hσ
  have himL := (shuffleOfFinset_image_castAdd S hS).symm
  have heqL := strictMono_fin_eq_of_image_eq hσ.1 hσ_mem.1 himL
  have hcompl : ∀ τ : Equiv.Perm (Fin (p + q)),
      Finset.univ.image (fun b : Fin q ↦ τ (Fin.natAdd p b)) =
        (Finset.univ.image (fun a : Fin p ↦ τ (Fin.castAdd q a)))ᶜ := fun τ ↦ by
    ext y; obtain ⟨x, rfl⟩ := τ.surjective y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, τ.injective.eq_iff]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x <;>
      simp only [exists_apply_eq_apply, not_true_eq_false, iff_false, true_iff, not_exists] <;>
      intro c h <;> have hv := congrArg Fin.val h <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv <;> omega
  have heqR := strictMono_fin_eq_of_image_eq hσ.2 hσ_mem.2
    (by rw [hcompl, hcompl]; exact congrArg Compl.compl himL)
  exact Equiv.ext fun x ↦ Fin.addCases (fun a ↦ congrFun heqL a) (fun b ↦ congrFun heqR b) x

@[simp]
theorem shuffles_zero_left (q : ℕ) : shuffles 0 q = {1} := by
  ext σ; refine ⟨fun hσ ↦ ?_, fun h ↦ Finset.mem_singleton.mp h ▸ mem_shuffles.mpr
    (isShuffle_one 0 q)⟩
  rw [Finset.mem_singleton, shuffle_eq_shuffleOfFinset hσ]
  symm; rw [shuffle_eq_shuffleOfFinset (mem_shuffles.mpr (isShuffle_one 0 q))]; congr 1

/-- Reindexing sums over $(p, q)$-shuffles onto $p$-element subsets of $\mathrm{Fin}\,(p + q)$. -/
theorem sum_shuffles_eq_powersetCard {M : Type*} [AddCommMonoid M] (p q : ℕ)
    (g : Equiv.Perm (Fin (p + q)) → M) :
    ∑ σ ∈ shuffles p q, g σ =
      ∑ S ∈ (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).attach,
        g (shuffleOfFinset S.1 (Finset.mem_powersetCard.mp S.2).2) :=
  Finset.sum_bij (fun σ _ ↦ ⟨Finset.univ.image (fun a : Fin p ↦ σ (Fin.castAdd q a)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa using Finset.card_image_of_injective Finset.univ
          (fun a b h ↦ Fin.castAdd_injective p q (σ.injective h))⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ h₁ _ h₂ h ↦ by
      have hv := congrArg Subtype.val h
      rw [shuffle_eq_shuffleOfFinset h₁, shuffle_eq_shuffleOfFinset h₂]; congr 1)
    (fun ⟨S, hS⟩ _ ↦ ⟨shuffleOfFinset S (Finset.mem_powersetCard.mp hS).2,
      shuffleOfFinset_mem_shuffles S _, Subtype.ext (shuffleOfFinset_image_castAdd S _)⟩)
    (fun σ hσ ↦ congrArg g (shuffle_eq_shuffleOfFinset hσ))

/-- The number of $(p, q)$-shuffles is $\binom{p+q}{p}$. -/
theorem card_shuffles (p q : ℕ) : (shuffles p q).card = (p + q).choose p := by
  simpa [Finset.card_powersetCard] using sum_shuffles_eq_powersetCard p q (fun _ ↦ (1 : ℕ))

end KoszulSignsAndShuffles

/-! ### 2. Shifted $L_\infty[1]$-algebras, homogeneous constructors, and subalgebras -/

section LInfinityAlgebra

/-- The $(p, q)$-shuffle Jacobi summand on pure homogeneous inputs $x_r \in L_{d(r)}$. -/
def jacobiSummand {R : Type u} [CommRing R] {L : ℤ → Type v}
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) (⨁ i : ℤ, L i))
    (p q : ℕ) (d : Fin (p + q) → ℤ) (x : ∀ r, L (d r)) : ⨁ i : ℤ, L i :=
  ∑ σ ∈ shuffles p q, koszulPermSign d σ • op (q + 1) (Fin.cons
    (op p (fun r ↦ DirectSum.of L (d (σ (Fin.castAdd q r))) (x (σ (Fin.castAdd q r)))))
    (fun s ↦ DirectSum.of L (d (σ (Fin.natAdd p s))) (x (σ (Fin.natAdd p s)))))

theorem jacobiSummand_def {R : Type u} [CommRing R] {L : ℤ → Type v}
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) (⨁ i : ℤ, L i))
    (p q : ℕ) (d : Fin (p + q) → ℤ) (x : ∀ r, L (d r)) :
    jacobiSummand op p q d x = ∑ σ ∈ shuffles p q, koszulPermSign d σ • op (q + 1) (Fin.cons
      (op p (fun r ↦ DirectSum.of L (d (σ (Fin.castAdd q r))) (x (σ (Fin.castAdd q r)))))
      (fun s ↦ DirectSum.of L (d (σ (Fin.natAdd p s))) (x (σ (Fin.natAdd p s))))) := by rfl

/-- A **shifted $L_\infty[1]$-algebra** structure on a $\mathbb{Z}$-graded family of $R$-modules
$L \colon \mathbb{Z} \to \mathrm{Type}\,v$. -/
@[ext]
structure Algebra (R : Type u) [CommRing R] (L : ℤ → Type v)
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)] where
  /-- The $k$-ary multilinear structure operation $l_k$ on $\bigoplus_{i \in \mathbb{Z}} L_i$. -/
  op : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) (⨁ i : ℤ, L i)
  /-- The $0$-ary operation vanishes. -/
  op_zero : op 0 = 0
  /-- Homogeneous inputs of degrees $d_r$ map into degree $(\sum_r d_r) + 1$. -/
  op_homogeneous : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (m : ℤ),
    m ≠ (∑ r, d r) + 1 → (op k (fun r ↦ DirectSum.of L (d r) (x r))) m = 0
  /-- Graded symmetry under $\sigma \in S_k$ with Koszul sign `koszulPermSign d σ`. -/
  op_symm : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (σ : Equiv.Perm (Fin k)),
    op k (fun r ↦ DirectSum.of L (d (σ r)) (x (σ r))) =
      koszulPermSign d σ • op k (fun r ↦ DirectSum.of L (d r) (x r))
  /-- The shifted higher Jacobi identity at every arity $n \ge 1$. -/
  jacobi : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d : Fin n → ℤ) (x : ∀ r, L (d r)),
    ∑ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand op i.1 (n - i.1)
        (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0

variable {R : Type u} [CommRing R] {L : ℤ → Type v}
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- Universal $R$-linear extension of homogeneous multilinear maps to `⨁ i : ℤ, L i`. -/
def liftMultilinearLinear {N : Type w} [AddCommGroup N] [Module R N] :
    ∀ k : ℕ, (∀ d : Fin k → ℤ, MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r)) N) →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) N
  | 0 =>
    { toFun := fun f ↦
        MultilinearMap.constOfIsEmpty (RingHom.id R) _ (f Fin.elim0 fun r ↦ Fin.elim0 r)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  | k + 1 =>
    { toFun := fun f ↦
        (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin (k + 1) ↦ ⨁ i : ℤ, L i) N).symm
          (DirectSum.toModule R ℤ
            (MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) N) fun i₀ ↦
            (liftMultilinearLinear k).comp
              (LinearMap.pi fun d' : Fin k → ℤ ↦ (f (Fin.cons i₀ d')).curryLeft))
      map_add' := fun _ _ ↦ by
        rw [← map_add]; congr 1; ext i₀ x₀ : 2
        simp only [LinearMap.add_apply, DirectSum.toModule_lof, LinearMap.comp_apply]
        rw [← map_add]; rfl
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext i₀ x₀ : 2
        simp only [LinearMap.smul_apply, DirectSum.toModule_lof, LinearMap.comp_apply]
        rw [← map_smul]; rfl }

/-- Universal extension of homogeneous multilinear maps on `L (d r)` to `⨁ i : ℤ, L i`. -/
def liftMultilinear {N : Type w} [AddCommGroup N] [Module R N] {k : ℕ}
    (f : ∀ d : Fin k → ℤ, MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r)) N) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) N :=
  liftMultilinearLinear (L := L) k f

theorem liftMultilinear_def {N : Type w} [AddCommGroup N] [Module R N] {k : ℕ}
    (f : ∀ d : Fin k → ℤ, MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r)) N) :
    liftMultilinear f = liftMultilinearLinear (L := L) k f := by rfl

@[simp]
theorem liftMultilinear_of {N : Type w} [AddCommGroup N] [Module R N] :
    ∀ {k : ℕ} (f : ∀ d : Fin k → ℤ, MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r)) N)
      (d : Fin k → ℤ) (x : ∀ r, L (d r)),
      liftMultilinear f (fun r ↦ DirectSum.of L (d r) (x r)) = f d x
  | 0, f, d, _ => by
    change f Fin.elim0 (fun r ↦ Fin.elim0 r) = f d _
    obtain rfl : d = Fin.elim0 := Subsingleton.elim _ _; congr; exact Subsingleton.elim _ _
  | k + 1, f, d, x => by
    have hcons : (fun r : Fin (k + 1) ↦ DirectSum.of L (d r) (x r)) =
        Fin.cons (DirectSum.lof R ℤ L (d 0) (x 0))
          (fun r : Fin k ↦ DirectSum.of L (Fin.tail d r) (x r.succ)) :=
      (Fin.cons_self_tail (fun r ↦ DirectSum.of L (d r) (x r))).symm
    have hstep : liftMultilinear f (Fin.cons (DirectSum.lof R ℤ L (d 0) (x 0))
          (fun r : Fin k ↦ DirectSum.of L (Fin.tail d r) (x r.succ))) =
        (DirectSum.toModule R ℤ (MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) N)
          (fun j ↦ (liftMultilinearLinear k).comp
            (LinearMap.pi fun e : Fin k → ℤ ↦ (f (Fin.cons j e)).curryLeft))
          (DirectSum.lof R ℤ L (d 0) (x 0)))
          (fun r : Fin k ↦ DirectSum.of L (Fin.tail d r) (x r.succ)) := rfl
    rw [hcons, hstep, DirectSum.toModule_lof]
    refine (liftMultilinear_of (fun e ↦ (f (Fin.cons (d 0) e)).curryLeft (x 0))
      (Fin.tail d) (fun r ↦ x r.succ)).trans ?_
    obtain ⟨i₀, d', h⟩ : ∃ i₀ d', Fin.cons i₀ d' = d := ⟨d 0, Fin.tail d, Fin.cons_self_tail d⟩
    subst h; exact congrArg (f (Fin.cons i₀ d')) (Fin.cons_self_tail x)

theorem multilinearMap_ext_of {N : Type w} [AddCommGroup N] [Module R N] :
    ∀ {k : ℕ} {g₁ g₂ : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) N},
      (∀ (d : Fin k → ℤ) (x : ∀ r, L (d r)),
        g₁ (fun r ↦ DirectSum.of L (d r) (x r)) = g₂ (fun r ↦ DirectSum.of L (d r) (x r))) →
      g₁ = g₂
  | 0, _, _, h => by
    ext z; rw [Subsingleton.elim z (fun r ↦ DirectSum.of L (Fin.elim0 r) (Fin.elim0 r))]
    exact h Fin.elim0 fun r ↦ Fin.elim0 r
  | _ + 1, _, _, h => by
    apply (multilinearCurryLeftEquiv (RingHom.id R) (fun _ ↦ ⨁ i : ℤ, L i) N).injective
    ext i₀ x₀ : 2; refine multilinearMap_ext_of fun d' x' ↦ ?_
    let dx : Fin (_ + 1) → Σ i : ℤ, L i := Fin.cons ⟨i₀, x₀⟩ (fun s ↦ ⟨d' s, x' s⟩)
    have hcons : Fin.cons (DirectSum.of L i₀ x₀) (fun r ↦ DirectSum.of L (d' r) (x' r)) =
        fun r ↦ DirectSum.of L (dx r).1 (dx r).2 := by ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
    exact (congrArg _ hcons).trans ((h (fun r ↦ (dx r).1) (fun r ↦ (dx r).2)).trans
      (congrArg _ hcons.symm))

theorem Algebra.op_of_eq_of (A : Algebra R L) (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) :
    A.op k (fun r ↦ DirectSum.of L (d r) (x r)) =
      DirectSum.of L ((∑ r, d r) + 1)
        ((A.op k (fun r ↦ DirectSum.of L (d r) (x r))) ((∑ r, d r) + 1)) := by
  ext m; by_cases hm : m = (∑ r, d r) + 1
  · subst hm; simp
  · rw [A.op_homogeneous k d x m hm, DirectSum.of_eq_of_ne _ _ _ hm]

theorem Algebra.sum_antidiagonal_jacobiSummand (A : Algebra R L) {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) :
    ∑ pq ∈ (Finset.antidiagonal n).attach,
      jacobiSummand A.op pq.1.1 pq.1.2
        (d ∘ finCongr (Finset.mem_antidiagonal.mp pq.2))
        (fun r ↦ x (finCongr (Finset.mem_antidiagonal.mp pq.2) r)) = 0 := by
  rw [← A.jacobi hn d x]; symm
  refine Finset.sum_bij_ne_zero
    (fun i _ _ ↦ ⟨(i.1, n - i.1), Finset.mem_antidiagonal.mpr
      (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)⟩)
    (fun _ _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ _ _ h ↦ Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) h))
    (fun ⟨⟨p, q⟩, hpq⟩ _ hpq_nz ↦ ?_) (fun _ _ _ ↦ rfl)
  have hpq_eq : p + q = n := Finset.mem_antidiagonal.mp hpq
  by_cases hp0 : p = 0
  · subst hp0; exfalso; apply hpq_nz; simp only [jacobiSummand, A.op_zero, zero_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [MultilinearMap.map_coord_zero _ (0 : Fin (q + 1)) rfl, smul_zero]
  · obtain rfl : q = n - p := by omega
    exact ⟨⟨p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, hpq_nz, rfl⟩

@[simp]
theorem Algebra.sq_zero_op_one (A : Algebra R L) (z : ⨁ i : ℤ, L i) :
    A.op 1 ![A.op 1 ![z]] = 0 := by
  let l1 : (⨁ i : ℤ, L i) →ₗ[R] (⨁ i : ℤ, L i) :=
    { toFun := fun u ↦ A.op 1 ![u]
      map_add' := fun u v ↦ by
        have h := (A.op 1).map_update_add ![u] 0 u v
        have h0 : Function.update (![u] : Fin 1 → _) 0 (u + v) = ![u + v] := by
          ext r; fin_cases r; rfl
        have h1 : Function.update (![u] : Fin 1 → _) 0 u = ![u] := by ext r; fin_cases r; rfl
        have h2 : Function.update (![u] : Fin 1 → _) 0 v = ![v] := by ext r; fin_cases r; rfl
        rwa [h0, h1, h2] at h
      map_smul' := fun c u ↦ by
        have h := (A.op 1).map_update_smul ![u] 0 c u
        have h0 : Function.update (![u] : Fin 1 → _) 0 (c • u) = ![c • u] := by
          ext r; fin_cases r; rfl
        have h1 : Function.update (![u] : Fin 1 → _) 0 u = ![u] := by ext r; fin_cases r; rfl
        rwa [h0, h1] at h }
  change l1 (l1 z) = 0
  refine DirectSum.induction_on z (by simp) (fun i x ↦ ?_) (fun u v hu hv ↦ by simp [hu, hv])
  have hj := A.jacobi (le_refl 1) (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ x)
  rw [show (Finset.Icc 1 1).attach = {⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩} from rfl,
    Finset.sum_singleton] at hj
  dsimp only [jacobiSummand] at hj
  rw [shuffles_zero_right, Finset.sum_singleton, koszulPermSign_one, one_smul] at hj
  have h1 : (fun _ : Fin 1 ↦ DirectSum.of L i x) = ![DirectSum.of L i x] := by
    funext r; fin_cases r; rfl
  have h2 : ∀ w : ⨁ j : ℤ, L j, Fin.cons w (fun _ : Fin 0 ↦ DirectSum.of L i x) = ![w] := by
    intro w; funext r; fin_cases r; rfl
  simpa [l1, h1, h2] using hj

/-- Constructor building an `LInfinity.Algebra` from homogeneous multilinear maps. -/
def Algebra.ofHomogeneous
    (homOp : ∀ (k : ℕ) (d : Fin k → ℤ), MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r))
      (L ((∑ r, d r) + 1)))
    (hzero : ∀ d : Fin 0 → ℤ, homOp 0 d = 0)
    (hsymm : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (σ : Equiv.Perm (Fin k)),
      DirectSum.of L ((∑ r, d (σ r)) + 1) (homOp k (d ∘ σ) (fun r ↦ x (σ r))) =
        koszulPermSign d σ • DirectSum.of L ((∑ r, d r) + 1) (homOp k d x))
    (hjacobi : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d : Fin n → ℤ) (x : ∀ r, L (d r)),
      ∑ i ∈ (Finset.Icc 1 n).attach,
        jacobiSummand
          (fun k ↦ liftMultilinear fun d' ↦
            (DirectSum.lof R ℤ L ((∑ r, d' r) + 1)).compMultilinearMap (homOp k d'))
          i.1 (n - i.1)
          (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
          (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0) :
    Algebra R L where
  op k := liftMultilinear fun d ↦
    (DirectSum.lof R ℤ L ((∑ r, d r) + 1)).compMultilinearMap (homOp k d)
  op_zero := multilinearMap_ext_of fun d _ ↦ by simp [hzero d]
  op_homogeneous k d x m hm := by
    rw [liftMultilinear_of]; simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm]
  op_symm k d x σ := by
    change liftMultilinear _ (fun r ↦ DirectSum.of L ((d ∘ σ) r) (x (σ r))) = _
    rw [liftMultilinear_of, liftMultilinear_of]; simpa [DirectSum.lof_eq_of] using hsymm k d x σ
  jacobi := hjacobi

@[simp]
theorem Algebra.ofHomogeneous_op_of
    (homOp : ∀ (k : ℕ) (d : Fin k → ℤ), MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r))
      (L ((∑ r, d r) + 1)))
    (hzero hsymm hjacobi) (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) :
    (Algebra.ofHomogeneous homOp hzero hsymm hjacobi).op k
        (fun r ↦ DirectSum.of L (d r) (x r)) =
      DirectSum.of L ((∑ r, d r) + 1) (homOp k d x) := by
  simp [Algebra.ofHomogeneous, DirectSum.lof_eq_of]

/-- A **graded $L_\infty[1]$-subalgebra** of `A : LInfinity.Algebra R L`. -/
@[ext]
structure Subalgebra (A : Algebra R L) where
  /-- The graded $R$-submodule in each degree $i \in \mathbb{Z}$. -/
  toSubmodule : ∀ i : ℤ, Submodule R (L i)
  /-- Closure under all structure operations on pure homogeneous inputs from $S$. -/
  op_mem : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)),
    (∀ r, x r ∈ toSubmodule (d r)) →
      ∀ m : ℤ, (A.op k (fun r ↦ DirectSum.of L (d r) (x r))) m ∈ toSubmodule m

/-- A **strict morphism** of shifted $L_\infty[1]$-algebras intertwining every $k$-ary
operation. -/
@[ext]
structure StrictHom {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (B : Algebra R M) (A : Algebra R L) where
  /-- Component $R$-linear maps $M_i \to L_i$ in each degree $i \in \mathbb{Z}$. -/
  toLinearMap : ∀ i : ℤ, M i →ₗ[R] L i
  /-- Compatibility with all $k$-ary multilinear operations. -/
  map_op : ∀ (k : ℕ) (z : Fin k → ⨁ i : ℤ, M i),
    DirectSum.lmap toLinearMap (B.op k z) = A.op k (fun r ↦ DirectSum.lmap toLinearMap (z r))

/-- The image of a strict $L_\infty[1]$-algebra morphism forms an `LInfinity.Subalgebra`. -/
def StrictHom.rangeSubalgebra {M : ℤ → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {B : Algebra R M} {A : Algebra R L} (f : StrictHom B A) : Subalgebra A where
  toSubmodule i := LinearMap.range (f.toLinearMap i)
  op_mem k d x hx m := by
    choose y hy using hx
    have harg : (fun r ↦ DirectSum.of L (d r) (x r)) =
        fun r ↦ DirectSum.lmap f.toLinearMap (DirectSum.of M (d r) (y r)) := by
      ext r j; rw [← DirectSum.lof_eq_of R ℤ M, DirectSum.lmap_lof, DirectSum.lof_eq_of, hy r]
    rw [harg, ← f.map_op k]
    exact ⟨(B.op k (fun r ↦ DirectSum.of M (d r) (y r))) m, by simp [DirectSum.lmap_apply]⟩

end LInfinityAlgebra

end LInfinity
