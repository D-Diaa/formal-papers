module

public import PaperLib.Algebra.DifferentialGraded.LInfinityFiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Getzler's Maurer--Cartan Twisting of Weakly Filtered $L_\infty[1]$-Algebras

This module proves the shifted higher Jacobi identity for the twisted operations `twistOp` at any
Maurer--Cartan element $\theta \in L_0$ and constructs Getzler's twisted $L_\infty[1]$-algebra
`WeakFiltration.twist` under standard Lean axioms.

## Main declarations

* `LInfinity.WeakFiltration.twist`: Getzler's twisted $L_\infty[1]$-algebra structure $A^\theta$.
* `LInfinity.WeakFiltration.twist_op`: definitional evaluation `(F.twist θ hθ).op = twistOp F θ`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

section Twisting

variable {R : Type u} [CommRing R] {L : ℤ → Type v}
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

private lemma choose_mul_invFact [_root_.Algebra ℚ R] (a b : ℕ) :
    ((a + b).choose a : R) * algebraMap ℚ R ((a + b).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (a.factorial : ℚ)⁻¹ * algebraMap ℚ R (b.factorial : ℚ)⁻¹ := by
  have hn : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial a b
  have hq : (((a + b).choose a : ℕ) : ℚ) * ((a + b).factorial : ℚ)⁻¹ =
      (a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹ := by
    have : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    have : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
    have : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
    field_simp; exact_mod_cast hn
  simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq


private lemma op_cons_thetaPrefix {A : Algebra R L} (θ : L 0) {b q : ℕ}
    {m₀ : ℤ} (w : L m₀) (d : Fin q → ℤ) (y : ∀ s, L (d s)) :
    A.op ((b + q) + 1) (Fin.cons (DirectSum.of L m₀ w)
        (thetaPrefix θ b (fun s ↦ DirectSum.of L (d s) (y s)))) =
      A.op (b + (q + 1)) (thetaPrefix θ b
        (Fin.cons (DirectSum.of L m₀ w) (fun s ↦ DirectSum.of L (d s) (y s)))) := by
  let dx : Fin (b + (q + 1)) → Σ i : ℤ, L i :=
    Fin.addCases (fun _ ↦ ⟨0, θ⟩) (Fin.cons ⟨m₀, w⟩ (fun s ↦ ⟨d s, y s⟩))
  have hdxL : ∀ i : Fin b, dx (Fin.castAdd (q + 1) i) = ⟨0, θ⟩ := Fin.addCases_left
  have hdxR : ∀ s : Fin (q + 1), dx (Fin.natAdd b s) =
      Fin.cons (α := fun _ ↦ Σ i : ℤ, L i) ⟨m₀, w⟩ (fun s' ↦ ⟨d s', y s'⟩) s := Fin.addCases_right
  let f : Fin (b + (q + 1)) → Fin (b + (q + 1)) := fun u ↦
    if u.1 = 0 then ⟨b, Nat.lt_add_of_pos_right (Nat.succ_pos q)⟩
    else if h : u.1 ≤ b then ⟨u.1 - 1, by omega⟩ else u
  let g : Fin (b + (q + 1)) → Fin (b + (q + 1)) := fun u ↦
    if h : u.1 < b then ⟨u.1 + 1, by omega⟩ else if u.1 = b then ⟨0, by omega⟩ else u
  have hf_val : ∀ u, (f u).1 = if u.1 = 0 then b else if u.1 ≤ b then u.1 - 1 else u.1 :=
    fun u ↦ by dsimp only [f]; split_ifs <;> rfl
  have hg_val : ∀ u, (g u).1 = if u.1 < b then u.1 + 1 else if u.1 = b then 0 else u.1 :=
    fun u ↦ by dsimp only [g]; split_ifs <;> rfl
  let π : Equiv.Perm (Fin (b + (q + 1))) :=
    { toFun := f, invFun := g
      left_inv := fun u ↦ Fin.ext (by
        have := u.2; change (g (f u)).1 = u.1; rw [hg_val, hf_val]; split_ifs at * <;> omega)
      right_inv := fun u ↦ Fin.ext (by
        have := u.2; change (f (g u)).1 = u.1; rw [hf_val, hg_val]; split_ifs at * <;> omega) }
  have hsign : koszulPermSign (fun u ↦ (dx u).1) π = 1 := by
    rw [koszulPermSign_def]
    refine Finset.prod_eq_one fun u _ ↦ Finset.prod_eq_one fun v _ ↦
      ite_eq_right_iff.mpr fun ⟨huv, hπ⟩ ↦ ?_
    have hv_lt : (π v).1 < b := by
      have : u.1 < v.1 := huv; have hπ' : (π v).1 < (π u).1 := hπ
      change (f v).1 < (f u).1 at hπ'; rw [hf_val, hf_val] at hπ'
      change (f v).1 < b; rw [hf_val]; split_ifs at hπ' ⊢ <;> omega
    have hdeg : (dx (π v)).1 = 0 := by
      rw [show π v = Fin.castAdd (q + 1) ⟨(π v).1, hv_lt⟩ from Fin.ext rfl, hdxL]
    simp [hdeg]
  have hsym := A.op_symm (b + (q + 1)) (fun u ↦ (dx u).1) (fun u ↦ (dx u).2) π
  rw [hsign, one_smul] at hsym
  have hR : thetaPrefix θ b
      (Fin.cons (DirectSum.of L m₀ w) (fun s ↦ DirectSum.of L (d s) (y s))) =
        fun u ↦ DirectSum.of L (dx u).1 (dx u).2 := by
    funext u; refine Fin.addCases (fun i ↦ ?_) (fun s ↦ Fin.cases ?_ (fun s' ↦ ?_) s) u
    · rw [thetaPrefix_castAdd, hdxL i]
    · rw [thetaPrefix_natAdd, Fin.cons_zero, hdxR 0]; rfl
    · rw [thetaPrefix_natAdd, Fin.cons_succ, hdxR s'.succ]; rfl
  rw [hR, ← hsym]
  rw [← (fun (m n : ℕ) (h : m = n) (z : Fin n → ⨁ i : ℤ, L i) ↦ by
    subst h; rfl : ∀ m n h z, A.op m (z ∘ finCongr h) = A.op n z) ((b + q) + 1) (b + (q + 1))
    (Nat.add_assoc b q 1)]
  congr 1; funext u; simp only [Function.comp_apply]
  refine Fin.cases ?_ (fun t ↦ Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) t) u
  · have hπ0 : π (finCongr (Nat.add_assoc b q 1) 0) = Fin.natAdd b 0 :=
      Fin.ext (by change (f _).1 = _; rw [hf_val]; simp)
    rw [Fin.cons_zero, hπ0, hdxR 0]; rfl
  · have hi := i.2
    have hπi : π (finCongr (Nat.add_assoc b q 1) (Fin.castAdd q i).succ) =
        Fin.castAdd (q + 1) i := Fin.ext (by
      change (f _).1 = i.1; rw [hf_val]
      have h1 : (finCongr (Nat.add_assoc b q 1) (Fin.castAdd q i).succ).1 = i.1 + 1 := rfl
      rw [h1, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; simp)
    rw [Fin.cons_succ, thetaPrefix_castAdd, hπi, hdxL i]
  · have hπs : π (finCongr (Nat.add_assoc b q 1) (Fin.natAdd b s).succ) =
        Fin.natAdd b s.succ := Fin.ext (by
      change (f _).1 = b + (s.1 + 1); rw [hf_val]
      have h1 : (finCongr (Nat.add_assoc b q 1) (Fin.natAdd b s).succ).1 = b + s.1 + 1 := rfl
      rw [h1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring)
    rw [Fin.cons_succ, thetaPrefix_natAdd, hπs, hdxR s.succ]; rfl


private def antidiagEmb (c : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun a ↦ (a, c - a), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[simp]
private lemma antidiagEmb_apply (c a : ℕ) : antidiagEmb c a = (a, c - a) := rfl

private lemma finset_antidiagonal_eq_map_range (c : ℕ) :
    Finset.antidiagonal c = (Finset.range (c + 1)).map (antidiagEmb c) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_map, Finset.mem_range, antidiagEmb_apply]
  constructor <;> intro h
  · exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
  · rcases h with ⟨a', ha', heq⟩
    cases heq
    omega

private lemma sum_triangle_sub_rect_mem {M : Type*} [AddCommGroup M] [Module R M]
    (P : Submodule R M) (f : ℕ → ℕ → M) (K : ℕ) (hmem : ∀ a b : ℕ, K ≤ a + b → f a b ∈ P) :
    (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, f ab.1 ab.2) -
      (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, f a b) ∈ P := by
  let R2 := ((Finset.range (2 * K) ×ˢ Finset.range (2 * K)).filter
    fun ab : ℕ × ℕ ↦ ab.1 + ab.2 < 2 * K ∧ ¬ (ab.1 < K ∧ ab.2 < K))
  have hdisj : Disjoint (Finset.range K ×ˢ Finset.range K) R2 :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [R2, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1
  have hunion : (Finset.range (2 * K)).biUnion Finset.antidiagonal =
      (Finset.range K ×ˢ Finset.range K) ∪ R2 := by
    ext ⟨a, b⟩
    simp only [R2, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_union,
      Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc, h⟩; subst h
      exact if hab : a < K ∧ b < K then Or.inl hab else Or.inr ⟨⟨by omega, by omega⟩, hc, hab⟩
    · rintro (⟨_, _⟩ | ⟨_, hc, _⟩)
      · exact ⟨a + b, by omega, rfl⟩
      · exact ⟨a + b, hc, rfl⟩
  have h1 : (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, f ab.1 ab.2) =
      ∑ ab ∈ (Finset.range (2 * K)).biUnion Finset.antidiagonal, f ab.1 ab.2 :=
    (Finset.sum_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun ab h₁ h₂ ↦
      hne ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂))).symm
  rw [h1, hunion, Finset.sum_union hdisj, Finset.sum_product, add_sub_cancel_left]
  refine Submodule.sum_mem P fun ⟨a, b⟩ hab ↦ hmem a b ?_
  simp only [R2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab; omega


private def splitFinset {c n : ℕ} (S₁ : Finset (Fin c)) (S₂ : Finset (Fin n)) :
    Finset (Fin (c + n)) :=
  Finset.univ.filter fun u ↦ if h : u.1 < c then ⟨u.1, h⟩ ∈ S₁ else ⟨u.1 - c, by omega⟩ ∈ S₂

private lemma splitFinset_card {c n : ℕ} (S₁ : Finset (Fin c)) (S₂ : Finset (Fin n)) :
    (splitFinset S₁ S₂).card = S₁.card + S₂.card := by
  rw [splitFinset, Finset.card_filter, Fin.sum_univ_add]; congr 1
  · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; simp [Fin.is_lt]
  · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext j
    simp [Fin.val_natAdd]

private lemma splitFinset_compl {c n : ℕ} (S₁ : Finset (Fin c)) (S₂ : Finset (Fin n)) :
    (splitFinset S₁ S₂)ᶜ = splitFinset S₁ᶜ S₂ᶜ := by
  ext u; simp only [Finset.mem_compl, splitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

private lemma splitFinset_orderEmbOfFin {c n a p : ℕ} (S₁ : Finset (Fin c)) (ha : S₁.card = a)
    (S₂ : Finset (Fin n)) (hp : S₂.card = p) (hS : (splitFinset S₁ S₂).card = a + p) :
    ⇑((splitFinset S₁ S₂).orderEmbOfFin hS) =
      Fin.addCases (fun i ↦ Fin.castAdd n (S₁.orderEmbOfFin ha i))
        (fun j ↦ Fin.natAdd c (S₂.orderEmbOfFin hp j)) := by
  symm; refine Finset.orderEmbOfFin_unique hS (fun u ↦ ?_) (fun u v huv ↦ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · rw [Fin.addCases_left]; simp [splitFinset, Fin.is_lt, Finset.orderEmbOfFin_mem]
    · rw [Fin.addCases_right]
      simp [splitFinset, show ¬ c + _ < c by omega, Finset.orderEmbOfFin_mem]
  · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) v)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) v) u huv <;> intro h
    · simp only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] at h ⊢
      exact (S₁.orderEmbOfFin ha).strictMono (Fin.lt_def.mpr h)
    · simp [Fin.addCases_left, Fin.addCases_right, Fin.lt_def]; omega
    · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h; omega
    · simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd] at h ⊢
      exact Nat.add_lt_add_left ((S₂.orderEmbOfFin hp).strictMono (Fin.lt_def.mpr (by omega))) c

private lemma sum_powerset_split {M : Type*} [AddCommMonoid M] (c n : ℕ)
    (g : Finset (Fin (c + n)) → M) :
    (∑ S : Finset (Fin (c + n)), g S) =
      ∑ S₁ : Finset (Fin c), ∑ S₂ : Finset (Fin n), g (splitFinset S₁ S₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun S _ ↦
      (Finset.univ.filter fun i : Fin c ↦ Fin.castAdd n i ∈ S,
       Finset.univ.filter fun j : Fin n ↦ Fin.natAdd c j ∈ S))
    (fun _ _ ↦ Finset.mem_univ _) (fun T₁ _ T₂ _ h ↦ ?_)
    (fun ⟨S₁, S₂⟩ _ ↦ ⟨splitFinset S₁ S₂, Finset.mem_univ _, Prod.ext
      (by ext i; simp [splitFinset, Fin.is_lt])
      (by ext j; simp [splitFinset, Fin.val_natAdd])⟩)
    (fun T _ ↦ congrArg g (by
      ext u; simp only [splitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact eq_iff_iff.mp (congrArg (· ∈ T) (Fin.ext rfl))
      · exact eq_iff_iff.mp (congrArg (· ∈ T) (Fin.ext (by simp; omega)))))
  ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · simpa using congrArg (fun p : Finset (Fin c) × Finset (Fin n) ↦ i ∈ p.1) h
  · simpa using congrArg (fun p : Finset (Fin c) × Finset (Fin n) ↦ j ∈ p.2) h

private noncomputable def subsetTerm {A : Algebra R L} (θ : L 0) {c n : ℕ}
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) (S : Finset (Fin (c + n))) : ⨁ i : ℤ, L i :=
  let a := S.card; let b := (c + n) - S.card
  let hS : a + b = c + n := Nat.add_sub_of_le (by simpa using Finset.card_le_univ S)
  let dx : Fin (c + n) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
  let σ := shuffleOfFinset (S.map (finCongr hS.symm).toEmbedding) (by simp [a])
  koszulPermSign ((fun u ↦ (dx u).1) ∘ finCongr hS) σ • A.op (b + 1) (Fin.cons
    (A.op a (fun i ↦ DirectSum.of L (dx (finCongr hS (σ (Fin.castAdd b i)))).1
      (dx (finCongr hS (σ (Fin.castAdd b i)))).2))
    (fun j ↦ DirectSum.of L (dx (finCongr hS (σ (Fin.natAdd a j)))).1
      (dx (finCongr hS (σ (Fin.natAdd a j)))).2))

private lemma subsetTerm_eq_of {A : Algebra R L} (θ : L 0) {c n a b : ℕ} (hab : a + b = c + n)
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) (S : Finset (Fin (c + n))) (hSa : S.card = a) :
    let dx : Fin (c + n) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
    let σ := shuffleOfFinset (S.map (finCongr hab.symm).toEmbedding) (by simp [hSa])
    subsetTerm (A := A) θ d x S =
      koszulPermSign ((fun u ↦ (dx u).1) ∘ finCongr hab) σ • A.op (b + 1) (Fin.cons
        (A.op a (fun i ↦ DirectSum.of L (dx (finCongr hab (σ (Fin.castAdd b i)))).1
          (dx (finCongr hab (σ (Fin.castAdd b i)))).2))
        (fun j ↦ DirectSum.of L (dx (finCongr hab (σ (Fin.natAdd a j)))).1
          (dx (finCongr hab (σ (Fin.natAdd a j)))).2)) := by
  subst hSa; obtain rfl : b = (c + n) - S.card := by omega
  rfl

private lemma sum_subsetTerm_eq_zero {A : Algebra R L} (θ : L 0) {c n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) :
    (∑ S : Finset (Fin (c + n)), subsetTerm (A := A) θ d x S) = 0 := by
  let dx : Fin (c + n) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
  rw [← A.sum_antidiagonal_jacobiSummand (by omega : 1 ≤ c + n)
    (fun u ↦ (dx u).1) (fun u ↦ (dx u).2)]
  symm
  simp_rw [jacobiSummand_def]
  rw [Finset.sum_sigma' (s := (Finset.antidiagonal (c + n)).attach)
    (t := fun pq ↦ shuffles pq.1.1 pq.1.2)]
  refine Finset.sum_bij
    (fun p _ ↦ Finset.univ.image fun i : Fin p.1.1.1 ↦
      finCongr (Finset.mem_antidiagonal.mp p.1.2) (p.2 (Fin.castAdd p.1.1.2 i)))
    (fun _ _ ↦ Finset.mem_univ _) (fun ⟨⟨⟨a₁, b₁⟩, h₁⟩, σ₁⟩ hp₁ ⟨⟨⟨a₂, b₂⟩, h₂⟩, σ₂⟩ hp₂ h ↦ ?_)
    (fun S _ ↦ ?_) (fun ⟨⟨⟨a, b⟩, hab⟩, σ⟩ hp ↦ ?_)
  · have hm₁ : σ₁ ∈ shuffles a₁ b₁ := (Finset.mem_sigma.mp hp₁).2
    have hm₂ : σ₂ ∈ shuffles a₂ b₂ := (Finset.mem_sigma.mp hp₂).2
    have hcard : ∀ {a b : ℕ} (hab : a + b = c + n) (σ : Equiv.Perm (Fin (a + b))),
        (Finset.univ.image fun i : Fin a ↦ finCongr hab (σ (Fin.castAdd b i))).card = a :=
      fun {a b} hab σ ↦ by
        rw [Finset.card_image_of_injective _ (fun i j hij ↦
          Fin.castAdd_injective a b (σ.injective ((finCongr hab).injective hij))), Finset.card_fin]
    have ha : a₁ = a₂ := by
      have h1 := hcard (Finset.mem_antidiagonal.mp h₁) σ₁
      have h2 := hcard (Finset.mem_antidiagonal.mp h₂) σ₂
      exact h1.symm.trans ((congrArg Finset.card h).trans h2)
    subst ha
    have hb : b₁ = b₂ := by
      have := Finset.mem_antidiagonal.mp h₁; have := Finset.mem_antidiagonal.mp h₂; omega
    subst hb
    have hσeq : σ₁ = σ₂ := by
      have him : Finset.univ.image (fun i : Fin a₁ ↦ σ₁ (Fin.castAdd b₁ i)) =
          Finset.univ.image (fun i : Fin a₁ ↦ σ₂ (Fin.castAdd b₁ i)) := by
        ext u
        simpa [Finset.mem_image] using congrArg (finCongr (Finset.mem_antidiagonal.mp h₁) u ∈ ·) h
      rw [shuffle_eq_shuffleOfFinset hm₁, shuffle_eq_shuffleOfFinset hm₂]; congr 1
    subst hσeq; rfl
  · set a := S.card; set b := (c + n) - a
    have hab : a + b = c + n := Nat.add_sub_of_le (by simpa using Finset.card_le_univ S)
    let S' := S.map (finCongr hab.symm).toEmbedding
    have hS' : S'.card = a := by simp [S', a]
    refine ⟨⟨⟨(a, b), Finset.mem_antidiagonal.mpr hab⟩, shuffleOfFinset S' hS'⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, shuffleOfFinset_mem_shuffles S' hS'⟩, ?_⟩
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [shuffleOfFinset_castAdd_apply]
      obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem S' hS' i)
      rwa [show finCongr hab (S'.orderEmbOfFin hS' i) = y from Fin.ext (by rw [← heq]; rfl)]
    · intro hu
      have hu' : finCongr hab.symm u ∈ S' := Finset.mem_map.mpr ⟨u, hu, rfl⟩
      have huniq : Finset.univ.image (fun i : Fin a ↦ S'.orderEmbOfFin hS' i) = S' := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact Finset.orderEmbOfFin_mem S' hS' i
        · rw [Finset.card_image_of_injective _ (S'.orderEmbOfFin hS').injective, Finset.card_fin]
          omega
      rcases Finset.mem_image.mp (huniq.symm ▸ hu') with ⟨i, -, hi⟩
      exact ⟨i, by rw [shuffleOfFinset_castAdd_apply, hi]; simp⟩
  · have hm : σ ∈ shuffles a b := (Finset.mem_sigma.mp hp).2
    have hab' := Finset.mem_antidiagonal.mp hab
    let T := Finset.univ.image fun i : Fin a ↦ finCongr hab' (σ (Fin.castAdd b i))
    have hTc : T.card = a := by
      simpa [T] using Finset.card_image_of_injective Finset.univ
        (fun i j hij ↦ Fin.castAdd_injective _ _ (σ.injective ((finCongr hab').injective hij)))
    have hT' : T.map (finCongr hab'.symm).toEmbedding =
        Finset.univ.image (fun i : Fin a ↦ σ (Fin.castAdd b i)) := by
      ext u; simp [T]
    have hσeq : σ = shuffleOfFinset (T.map (finCongr hab'.symm).toEmbedding) (by simp [hTc]) := by
      rw [shuffle_eq_shuffleOfFinset hm]; congr 1; exact hT'.symm
    rw [subsetTerm_eq_of θ hab' d x T hTc]
    change koszulPermSign ((fun u ↦ (dx u).1) ∘ finCongr hab') σ • _ = _
    rw [← hσeq]; rfl

private lemma finCongr_orderEmbOfFin_map {m n : ℕ} (h : m = n) (T : Finset (Fin n)) {k : ℕ}
    (hk : (T.map (finCongr h.symm).toEmbedding).card = k) (hT : T.card = k) (i : Fin k) :
    finCongr h ((T.map (finCongr h.symm).toEmbedding).orderEmbOfFin hk i) =
      T.orderEmbOfFin hT i := by
  subst h
  have hmap : T.map (finCongr (rfl : m = m)).toEmbedding = T := by ext u; simp
  exact Fin.ext <| congrArg Fin.val <| congrFun (Finset.orderEmbOfFin_unique hT
    (fun j ↦ (Finset.ext_iff.mp hmap _).mp (Finset.orderEmbOfFin_mem (T.map _) hk j))
    ((T.map _).orderEmbOfFin hk).strictMono) i

private lemma subsetTerm_splitFinset {A : Algebra R L} (θ : L 0) {c n : ℕ}
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) (S₁ : Finset (Fin c)) (S₂ : Finset (Fin n)) :
    let a := S₁.card; let b := c - a; let p := S₂.card; let q := n - p
    have hn : p + q = n := Nat.add_sub_of_le (by simpa using Finset.card_le_univ S₂)
    let σ₂ := shuffleOfFinset (S₂.map (finCongr hn.symm).toEmbedding) (by simp [p])
    subsetTerm (A := A) θ d x (splitFinset S₁ S₂) =
      koszulPermSign (d ∘ finCongr hn) σ₂ •
        A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons
          (A.op (a + p) (thetaPrefix θ a (fun r : Fin p ↦
            DirectSum.of L (d (finCongr hn (σ₂ (Fin.castAdd q r))))
              (x (finCongr hn (σ₂ (Fin.castAdd q r)))))))
          (fun s : Fin q ↦
            DirectSum.of L (d (finCongr hn (σ₂ (Fin.natAdd p s))))
              (x (finCongr hn (σ₂ (Fin.natAdd p s))))))) := by
  intro a b p q hn σ₂
  have hc : a + b = c := Nat.add_sub_of_le (by simpa using Finset.card_le_univ S₁)
  have hab : (a + p) + (b + q) = c + n := by omega
  have hS : (splitFinset S₁ S₂).card = a + p := splitFinset_card S₁ S₂
  have hS₁c : S₁ᶜ.card = b := by have h := Finset.card_compl S₁; simp at h; omega
  have hS₂c : S₂ᶜ.card = q := by have h := Finset.card_compl S₂; simp at h; omega
  have hSc : (splitFinset S₁ S₂)ᶜ.card = b + q := by
    rw [splitFinset_compl, splitFinset_card, hS₁c, hS₂c]
  have hSc' : (splitFinset S₁ᶜ S₂ᶜ).card = b + q := by rw [splitFinset_card, hS₁c, hS₂c]
  let S := splitFinset S₁ S₂
  let σ := shuffleOfFinset (S.map (finCongr hab.symm).toEmbedding) (by simp [S, hS])
  let dx : Fin (c + n) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
  have hdxL : ∀ i : Fin c, dx (Fin.castAdd n i) = ⟨0, θ⟩ := Fin.addCases_left
  have hdxR : ∀ r : Fin n, dx (Fin.natAdd c r) = ⟨d r, x r⟩ := Fin.addCases_right
  have hcast : ∀ i : Fin (a + p),
      finCongr hab (σ (Fin.castAdd (b + q) i)) = S.orderEmbOfFin hS i := fun i ↦ by
    rw [shuffleOfFinset_castAdd_apply]; exact finCongr_orderEmbOfFin_map hab S _ hS i
  have hnat : ∀ j : Fin (b + q),
      finCongr hab (σ (Fin.natAdd (a + p) j)) = Sᶜ.orderEmbOfFin hSc j := fun j ↦ by
    have hmap : (S.map (finCongr hab.symm).toEmbedding)ᶜ.card = b + q := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, hS]; omega
    rw [shuffleOfFinset_natAdd_apply _ _ hmap j]
    have hc_eq : (S.map (finCongr hab.symm).toEmbedding)ᶜ =
        Sᶜ.map (finCongr hab.symm).toEmbedding := by
      ext u; simp [Finset.mem_compl]
    have hmap' : (Sᶜ.map (finCongr hab.symm).toEmbedding).card = b + q := by
      rw [Finset.card_map, hSc]
    have hord : ((S.map (finCongr hab.symm).toEmbedding)ᶜ).orderEmbOfFin hmap j =
        (Sᶜ.map (finCongr hab.symm).toEmbedding).orderEmbOfFin hmap' j :=
      congrFun (Finset.orderEmbOfFin_unique hmap'
        (fun k ↦ by rw [← hc_eq]; exact Finset.orderEmbOfFin_mem _ hmap k)
        (((S.map _ )ᶜ).orderEmbOfFin hmap).strictMono) j
    rw [hord]; exact finCongr_orderEmbOfFin_map hab Sᶜ _ hSc j
  have hcast2 : ∀ r : Fin p, finCongr hn (σ₂ (Fin.castAdd q r)) = S₂.orderEmbOfFin rfl r :=
    fun r ↦ by
      rw [shuffleOfFinset_castAdd_apply]; exact finCongr_orderEmbOfFin_map hn S₂ _ rfl r
  have hnat2 : ∀ s : Fin q, finCongr hn (σ₂ (Fin.natAdd p s)) = S₂ᶜ.orderEmbOfFin hS₂c s :=
    fun s ↦ by
      have hmap : (S₂.map (finCongr hn.symm).toEmbedding)ᶜ.card = q := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_map]; omega
      rw [shuffleOfFinset_natAdd_apply _ _ hmap s]
      have hc_eq : (S₂.map (finCongr hn.symm).toEmbedding)ᶜ =
          S₂ᶜ.map (finCongr hn.symm).toEmbedding := by
        ext u; simp [Finset.mem_compl]
      have hmap' : (S₂ᶜ.map (finCongr hn.symm).toEmbedding).card = q := by
        rw [Finset.card_map, hS₂c]
      have hord : ((S₂.map (finCongr hn.symm).toEmbedding)ᶜ).orderEmbOfFin hmap s =
          (S₂ᶜ.map (finCongr hn.symm).toEmbedding).orderEmbOfFin hmap' s :=
        congrFun (Finset.orderEmbOfFin_unique hmap'
          (fun k ↦ by rw [← hc_eq]; exact Finset.orderEmbOfFin_mem _ hmap k)
          (((S₂.map _ )ᶜ).orderEmbOfFin hmap).strictMono) s
      rw [hord]; exact finCongr_orderEmbOfFin_map hn S₂ᶜ _ hS₂c s
  have heqS : ∀ u : Fin (a + p), S.orderEmbOfFin hS u =
      Fin.addCases (fun i ↦ Fin.castAdd n (S₁.orderEmbOfFin rfl i))
        (fun j ↦ Fin.natAdd c (S₂.orderEmbOfFin rfl j)) u :=
    congrFun (splitFinset_orderEmbOfFin S₁ rfl S₂ rfl hS)
  have heqSc : ∀ u : Fin (b + q), Sᶜ.orderEmbOfFin hSc u =
      Fin.addCases (fun i ↦ Fin.castAdd n (S₁ᶜ.orderEmbOfFin hS₁c i))
        (fun j ↦ Fin.natAdd c (S₂ᶜ.orderEmbOfFin hS₂c j)) u := by
    have hcomp := congrFun (splitFinset_orderEmbOfFin S₁ᶜ hS₁c S₂ᶜ hS₂c hSc')
    have hS' : Sᶜ = splitFinset S₁ᶜ S₂ᶜ := splitFinset_compl S₁ S₂
    intro u
    exact (congrFun (Finset.orderEmbOfFin_unique hSc
      (fun j ↦ by rw [hS']; exact Finset.orderEmbOfFin_mem (splitFinset S₁ᶜ S₂ᶜ) hSc' j)
      ((splitFinset S₁ᶜ S₂ᶜ).orderEmbOfFin hSc').strictMono) u).symm.trans (hcomp u)
  have hsign : koszulPermSign ((fun u ↦ (dx u).1) ∘ finCongr hab) σ =
      koszulPermSign (d ∘ finCongr hn) σ₂ := by
    rw [koszulPermSign_of_mem_shuffles _ (shuffleOfFinset_mem_shuffles _ _),
      koszulPermSign_of_mem_shuffles _ (shuffleOfFinset_mem_shuffles _ _)]
    rw [Fin.prod_univ_add (a := a) (b := p)]
    simp_rw [Fin.prod_univ_add (a := b) (b := q), Finset.prod_mul_distrib]
    have hZ1 : (∏ i₁ : Fin a, ∏ j : Fin (b + q),
        if σ (Fin.natAdd (a + p) j) < σ (Fin.castAdd (b + q) (Fin.castAdd p i₁))
        then ((dx (finCongr hab (σ (Fin.castAdd (b + q) (Fin.castAdd p i₁))))).1 *
          (dx (finCongr hab (σ (Fin.natAdd (a + p) j)))).1).negOnePow else 1) = 1 :=
      Finset.prod_eq_one fun i₁ _ ↦ Finset.prod_eq_one fun j _ ↦ by
        rw [hcast, heqS, Fin.addCases_left, hdxL]; simp
    have hZ2 : (∏ i₂ : Fin p, ∏ j₁ : Fin b,
        if σ (Fin.natAdd (a + p) (Fin.castAdd q j₁)) < σ (Fin.castAdd (b + q) (Fin.natAdd a i₂))
        then ((dx (finCongr hab (σ (Fin.castAdd (b + q) (Fin.natAdd a i₂))))).1 *
          (dx (finCongr hab (σ (Fin.natAdd (a + p) (Fin.castAdd q j₁))))).1).negOnePow
        else 1) = 1 :=
      Finset.prod_eq_one fun i₂ _ ↦ Finset.prod_eq_one fun j₁ _ ↦ by
        rw [hnat, heqSc, Fin.addCases_left, hdxL]; simp
    dsimp only [σ] at hZ1 hZ2
    simp_rw [Fin.prod_univ_add (a := b) (b := q), Finset.prod_mul_distrib] at hZ1
    dsimp only [Function.comp_apply]
    rw [hZ1, one_mul, hZ2, one_mul]
    refine Finset.prod_congr rfl fun i₂ _ ↦ Finset.prod_congr rfl fun j₂ _ ↦ ?_
    have hdeg1 : (dx (finCongr hab (σ (Fin.castAdd (b + q) (Fin.natAdd a i₂))))).1 =
        d (finCongr hn (σ₂ (Fin.castAdd q i₂))) := by
      rw [hcast, heqS, Fin.addCases_right, hdxR, hcast2]
    have hdeg2 : (dx (finCongr hab (σ (Fin.natAdd (a + p) (Fin.natAdd b j₂))))).1 =
        d (finCongr hn (σ₂ (Fin.natAdd p j₂))) := by
      rw [hnat, heqSc, Fin.addCases_right, hdxR, hnat2]
    have hlt : σ (Fin.natAdd (a + p) (Fin.natAdd b j₂)) <
        σ (Fin.castAdd (b + q) (Fin.natAdd a i₂)) ↔
        σ₂ (Fin.natAdd p j₂) < σ₂ (Fin.castAdd q i₂) := by
      have h1 : ∀ u v : Fin ((a + p) + (b + q)),
          u < v ↔ (finCongr hab u).1 < (finCongr hab v).1 := fun _ _ ↦ Iff.rfl
      have h2 : ∀ u v : Fin (p + q), u < v ↔ (finCongr hn u).1 < (finCongr hn v).1 :=
        fun _ _ ↦ Iff.rfl
      rw [h1, hnat, heqSc, Fin.addCases_right, hcast, heqS, Fin.addCases_right]
      rw [h2, hnat2, hcast2]
      simp only [Fin.val_natAdd, add_lt_add_iff_left]
    rw [hdeg1, hdeg2]
    have hcond : (if σ (Fin.natAdd (a + p) (Fin.natAdd b j₂)) <
          σ (Fin.castAdd (b + q) (Fin.natAdd a i₂)) then
        (d (finCongr hn (σ₂ (Fin.castAdd q i₂))) *
          d (finCongr hn (σ₂ (Fin.natAdd p j₂)))).negOnePow
        else 1) =
        if σ₂ (Fin.natAdd p j₂) < σ₂ (Fin.castAdd q i₂) then
        (d (finCongr hn (σ₂ (Fin.castAdd q i₂))) *
          d (finCongr hn (σ₂ (Fin.natAdd p j₂)))).negOnePow
        else 1 := by
      by_cases hR : σ₂ (Fin.natAdd p j₂) < σ₂ (Fin.castAdd q i₂)
      · have hL : σ (Fin.natAdd (a + p) (Fin.natAdd b j₂)) <
            σ (Fin.castAdd (b + q) (Fin.natAdd a i₂)) := hlt.mpr hR
        rw [ite_eq_left_of_eq_true _ _ (eq_true hL),
          ite_eq_left_of_eq_true _ _ (eq_true hR)]
      · have hL : ¬ (σ (Fin.natAdd (a + p) (Fin.natAdd b j₂)) <
            σ (Fin.castAdd (b + q) (Fin.natAdd a i₂))) := mt hlt.mp hR
        rw [ite_eq_right_of_eq_false _ _ (eq_false hL),
          ite_eq_right_of_eq_false _ _ (eq_false hR)]
    exact hcond
  have hinner : (fun i : Fin (a + p) ↦ DirectSum.of L
      (dx (finCongr hab (σ (Fin.castAdd (b + q) i)))).1
      (dx (finCongr hab (σ (Fin.castAdd (b + q) i)))).2) =
      thetaPrefix θ a (fun r : Fin p ↦ DirectSum.of L (d (finCongr hn (σ₂ (Fin.castAdd q r))))
        (x (finCongr hn (σ₂ (Fin.castAdd q r))))) := by
    funext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [hcast, heqS, Fin.addCases_left, hdxL, thetaPrefix_castAdd]
    · rw [hcast, heqS, Fin.addCases_right, hdxR, thetaPrefix_natAdd, ← hcast2]
  have houter : (fun j : Fin (b + q) ↦ DirectSum.of L
      (dx (finCongr hab (σ (Fin.natAdd (a + p) j)))).1
      (dx (finCongr hab (σ (Fin.natAdd (a + p) j)))).2) =
      thetaPrefix θ b (fun s : Fin q ↦ DirectSum.of L (d (finCongr hn (σ₂ (Fin.natAdd p s))))
        (x (finCongr hn (σ₂ (Fin.natAdd p s))))) := by
    funext j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [hnat, heqSc, Fin.addCases_left, hdxL, thetaPrefix_castAdd]
    · rw [hnat, heqSc, Fin.addCases_right, hdxR, thetaPrefix_natAdd, ← hnat2]
  rw [subsetTerm_eq_of θ hab d x S hS]
  change koszulPermSign ((fun u ↦ (dx u).1) ∘ finCongr hab) σ •
    A.op ((b + q) + 1) (Fin.cons (A.op (a + p) _) _) = _
  rw [hsign, hinner, houter]; congr 1
  let dx_in : Fin (a + p) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩)
    (fun r ↦ ⟨d (finCongr hn (σ₂ (Fin.castAdd q r))), x (finCongr hn (σ₂ (Fin.castAdd q r)))⟩)
  have hdx_inL : ∀ i : Fin a, dx_in (Fin.castAdd p i) = ⟨0, θ⟩ := Fin.addCases_left
  have hdx_inR : ∀ r : Fin p, dx_in (Fin.natAdd a r) =
      ⟨d (finCongr hn (σ₂ (Fin.castAdd q r))), x (finCongr hn (σ₂ (Fin.castAdd q r)))⟩ :=
    Fin.addCases_right
  have harg_in : thetaPrefix θ a (fun r : Fin p ↦
      DirectSum.of L (d (finCongr hn (σ₂ (Fin.castAdd q r))))
        (x (finCongr hn (σ₂ (Fin.castAdd q r))))) =
      fun i ↦ DirectSum.of L (dx_in i).1 (dx_in i).2 := by
    funext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [thetaPrefix_castAdd, hdx_inL i₁]
    · rw [thetaPrefix_natAdd, hdx_inR i₂]
  rw [harg_in, A.op_of_eq_of]
  exact op_cons_thetaPrefix θ _ (fun s ↦ d (finCongr hn (σ₂ (Fin.natAdd p s))))
    (fun s ↦ x (finCongr hn (σ₂ (Fin.natAdd p s))))


private lemma directSum_of_cast {L : ℤ → Type v} [∀ i, AddCommGroup (L i)]
    {i j : ℤ} (h : i = j) (v : L i) :
    DirectSum.of L j (cast (congrArg L h) v) = DirectSum.of L i v := by
  subst h; rfl

private lemma mem_fil_cast {A : Algebra R L} (F : WeakFiltration A)
    {n : ℕ} {i j : ℤ} (h : i = j) {v : L i} (hv : v ∈ F.fil n i) :
    cast (congrArg L h) v ∈ F.fil n j := by
  subst h; exact hv

private lemma op_congr {A : Algebra R L} {m n : ℕ} (h : m = n)
    (z : Fin n → ⨁ i : ℤ, L i) :
    A.op m (z ∘ finCongr h) = A.op n z := by
  subst h; rfl

private lemma subsetTerm_splitFinset_empty_right {A : Algebra R L} (θ : L 0) {c n : ℕ}
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) (S₁ : Finset (Fin c)) :
    subsetTerm (A := A) θ d x (splitFinset S₁ (∅ : Finset (Fin n))) =
      A.op ((c - S₁.card) + (n + 1)) (thetaPrefix θ (c - S₁.card) (Fin.cons
        (A.op S₁.card (fun _ ↦ DirectSum.of L 0 θ))
        (fun r ↦ DirectSum.of L (d r) (x r)))) := by
  have hsub := subsetTerm_splitFinset (A := A) θ d x S₁ (∅ : Finset (Fin n))
  have h0 : (∅ : Finset (Fin n)).card = 0 := rfl
  have hn : (∅ : Finset (Fin n)).card + (n - (∅ : Finset (Fin n)).card) = n :=
    Nat.add_sub_of_le (by simp)
  have hσ0 : shuffleOfFinset ((∅ : Finset (Fin n)).map (finCongr hn.symm).toEmbedding)
      (by simp) = 1 :=
    Finset.mem_singleton.mp ((shuffles_zero_left _) ▸ shuffleOfFinset_mem_shuffles _ _)
  dsimp only at hsub; rw [hσ0, koszulPermSign_one, one_smul] at hsub
  have h_in : A.op (S₁.card + (∅ : Finset (Fin n)).card) (thetaPrefix θ S₁.card (fun r ↦
      DirectSum.of L (d (finCongr hn ((1 : Equiv.Perm (Fin ((∅ : Finset (Fin n)).card +
        (n - (∅ : Finset (Fin n)).card)))) (Fin.castAdd (n - (∅ : Finset (Fin n)).card) r))))
        (x _))) = A.op S₁.card (fun _ ↦ DirectSum.of L 0 θ) := by
    rw [← op_congr (Nat.add_zero S₁.card)]
    congr 1; funext u
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ absurd r.2 (by simp [h0])) u
    rw [thetaPrefix_castAdd]; rfl
  have hlen : (c - S₁.card) + ((n - (∅ : Finset (Fin n)).card) + 1) =
      (c - S₁.card) + (n + 1) := by omega
  rw [hsub, h_in, ← op_congr hlen]
  congr 1; funext u; simp only [Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun t ↦ Fin.cases ?_ (fun s ↦ ?_) t) u
  · have hu : finCongr hlen (Fin.castAdd ((n - (∅ : Finset (Fin n)).card) + 1) i) =
        Fin.castAdd (n + 1) i := Fin.ext rfl
    rw [hu, thetaPrefix_castAdd, thetaPrefix_castAdd]
  · have hu : finCongr hlen (Fin.natAdd (c - S₁.card)
        (0 : Fin ((n - (∅ : Finset (Fin n)).card) + 1))) =
        Fin.natAdd (c - S₁.card) (0 : Fin (n + 1)) := Fin.ext rfl
    rw [hu, thetaPrefix_natAdd, thetaPrefix_natAdd]; rfl
  · let s' : Fin n := ⟨s.1, by omega⟩
    have hu : finCongr hlen (Fin.natAdd (c - S₁.card) s.succ) =
        Fin.natAdd (c - S₁.card) s'.succ := Fin.ext rfl
    rw [hu, thetaPrefix_natAdd, thetaPrefix_natAdd, Fin.cons_succ, Fin.cons_succ]
    have hidx : finCongr hn ((1 : Equiv.Perm (Fin ((∅ : Finset (Fin n)).card +
        (n - (∅ : Finset (Fin n)).card))))
        (Fin.natAdd (∅ : Finset (Fin n)).card s)) = s' :=
      Fin.ext ((congrArg (· + s.1) h0).trans (zero_add s.1))
    rw [hidx]


private lemma twist_jacobi [_root_.Algebra ℚ R] {A : Algebra R L} (F : WeakFiltration A)
    (θ : L 0) (hθ : F.IsMaurerCartan θ) {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℤ) (x : ∀ r, L (d r)) :
    ∑ i ∈ (Finset.Icc 1 n).attach,
      jacobiSummand (twistOp F θ) i.1 (n - i.1)
        (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2))
        (fun r ↦ x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2) r)) = 0 := by
  ext m
  refine F.ext_mod_fil fun M ↦ ?_
  rw [DirectSum.zero_apply, sub_zero, DirectSum.sum_apply]
  let K₁ := max F.index (M + 1)
  have hM_mc : ∃ M_mc : ℕ, ∀ b ∈ Finset.range K₁, ∀ v ∈ F.fil (M_mc + 1) 1,
      (A.op (b + (n + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L 1 v)
        (fun r ↦ DirectSum.of L (d r) (x r))))) m ∈ F.fil (M + 1) m := by
    have hcont : ∀ b : ℕ, ∃ Mb : ℕ, ∀ v ∈ F.fil (Mb + 1) 1,
        (A.op (b + (n + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L 1 v)
          (fun r ↦ DirectSum.of L (d r) (x r))))) m ∈ F.fil (M + 1) m := fun b ↦ by
      let dz : Fin (b + (n + 1)) → ℤ := Fin.addCases (fun _ ↦ 0) (Fin.cons 1 d)
      have hdzL : ∀ i : Fin b, dz (Fin.castAdd (n + 1) i) = 0 := Fin.addCases_left
      have hdzR0 : dz (Fin.natAdd b 0) = 1 := by simp [dz]
      have hdzRs : ∀ s : Fin n, dz (Fin.natAdd b s.succ) = d s := fun s ↦ by simp [dz]
      let xz : ∀ u, L (dz u) := Fin.addCases (motive := fun u ↦ L (dz u))
        (fun i ↦ cast (congrArg L (hdzL i).symm) θ)
        (Fin.cases (motive := fun s ↦ L (dz (Fin.natAdd b s)))
          (cast (congrArg L hdzR0.symm) (0 : L 1))
          (fun s ↦ cast (congrArg L (hdzRs s).symm) (x s)))
      obtain ⟨Mb, hMb⟩ := F.op_continuous (b + (n + 1)) dz xz (Fin.natAdd b 0) m M
      refine ⟨Mb, fun v hv ↦ ?_⟩
      have heq : thetaPrefix θ b (Fin.cons (DirectSum.of L 1 v)
          (fun r ↦ DirectSum.of L (d r) (x r))) =
          Function.update (fun u ↦ DirectSum.of L (dz u) (xz u)) (Fin.natAdd b 0)
            (DirectSum.of L 1 v) := by
        funext u; refine Fin.addCases (fun i ↦ ?_) (fun s ↦ Fin.cases ?_ (fun s' ↦ ?_) s) u
        · have hne : Fin.castAdd (n + 1) i ≠ Fin.natAdd b 0 := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hxz : xz (Fin.castAdd (n + 1) i) = cast (congrArg L (hdzL i).symm) θ :=
            Fin.addCases_left i
          rw [thetaPrefix_castAdd, Function.update_of_ne hne, hxz,
            directSum_of_cast (hdzL i).symm]
        · simp
        · have hne : Fin.natAdd b s'.succ ≠ Fin.natAdd b 0 := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          have hxz : xz (Fin.natAdd b s'.succ) = cast (congrArg L (hdzRs s').symm) (x s') := by
            simp [xz]
          rw [thetaPrefix_natAdd, Fin.cons_succ, Function.update_of_ne hne, hxz,
            directSum_of_cast (hdzRs s').symm]
      rw [heq, ← directSum_of_cast hdzR0.symm v]
      exact hMb _ (mem_fil_cast F hdzR0.symm hv)
    choose Mb hMb using hcont
    refine ⟨(Finset.range K₁).sup Mb, fun b hb v hv ↦ hMb b _ ?_⟩
    exact F.antitone_succ 1 (Finset.le_sup hb) hv
  obtain ⟨M_mc, hM_mc⟩ := hM_mc
  have hM_in : ∃ M_in : ℕ, ∀ (i : { i // i ∈ Finset.Icc 1 n })
      (σ : Equiv.Perm (Fin (i.1 + (n - i.1)))), ∀ b ∈ Finset.range K₁,
      let p := i.1; let q := n - i.1
      let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
      let d_in : Fin p → ℤ := fun r ↦ d (finCongr hpq (σ (Fin.castAdd q r)))
      let s_in : ℤ := (∑ r, d_in r) + 1
      ∀ v ∈ F.fil (M_in + 1) s_in,
        (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in v)
          (fun s ↦ DirectSum.of L (d (finCongr hpq (σ (Fin.natAdd p s))))
            (x (finCongr hpq (σ (Fin.natAdd p s)))))))) m ∈ F.fil (M + 1) m := by
    have hcont : ∀ (i : { i // i ∈ Finset.Icc 1 n }) (σ : Equiv.Perm (Fin (i.1 + (n - i.1))))
        (b : ℕ), ∃ Mb : ℕ,
        let p := i.1; let q := n - i.1
        let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
        let d_in : Fin p → ℤ := fun r ↦ d (finCongr hpq (σ (Fin.castAdd q r)))
        let s_in : ℤ := (∑ r, d_in r) + 1
        ∀ v ∈ F.fil (Mb + 1) s_in,
          (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in v)
            (fun s ↦ DirectSum.of L (d (finCongr hpq (σ (Fin.natAdd p s))))
              (x (finCongr hpq (σ (Fin.natAdd p s)))))))) m ∈ F.fil (M + 1) m := fun i σ b ↦ by
      let p := i.1; let q := n - i.1
      let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
      let s_in : ℤ := (∑ r : Fin p, d (finCongr hpq (σ (Fin.castAdd q r)))) + 1
      let d_tail : Fin q → ℤ := fun s ↦ d (finCongr hpq (σ (Fin.natAdd p s)))
      let x_tail : ∀ s : Fin q, L (d_tail s) := fun s ↦ x (finCongr hpq (σ (Fin.natAdd p s)))
      let dz : Fin (b + (q + 1)) → ℤ := Fin.addCases (fun _ ↦ 0) (Fin.cons s_in d_tail)
      have hdzL : ∀ k : Fin b, dz (Fin.castAdd (q + 1) k) = 0 := Fin.addCases_left
      have hdzR0 : dz (Fin.natAdd b 0) = s_in := by simp [dz]
      have hdzRs : ∀ s : Fin q, dz (Fin.natAdd b s.succ) = d_tail s := fun s ↦ by simp [dz]
      let xz : ∀ u, L (dz u) := Fin.addCases (motive := fun u ↦ L (dz u))
        (fun k ↦ cast (congrArg L (hdzL k).symm) θ)
        (Fin.cases (motive := fun s ↦ L (dz (Fin.natAdd b s)))
          (cast (congrArg L hdzR0.symm) (0 : L s_in))
          (fun s ↦ cast (congrArg L (hdzRs s).symm) (x_tail s)))
      obtain ⟨Mb, hMb⟩ := F.op_continuous (b + (q + 1)) dz xz (Fin.natAdd b 0) m M
      refine ⟨Mb, fun v hv ↦ ?_⟩
      have heq : thetaPrefix θ b (Fin.cons (DirectSum.of L s_in v)
          (fun s ↦ DirectSum.of L (d_tail s) (x_tail s))) =
          Function.update (fun u ↦ DirectSum.of L (dz u) (xz u)) (Fin.natAdd b 0)
            (DirectSum.of L s_in v) := by
        funext u; refine Fin.addCases (fun k ↦ ?_) (fun s ↦ Fin.cases ?_ (fun s' ↦ ?_) s) u
        · have hne : Fin.castAdd (q + 1) k ≠ Fin.natAdd b 0 := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hxz : xz (Fin.castAdd (q + 1) k) = cast (congrArg L (hdzL k).symm) θ :=
            Fin.addCases_left k
          rw [thetaPrefix_castAdd, Function.update_of_ne hne, hxz,
            directSum_of_cast (hdzL k).symm]
        · simp
        · have hne : Fin.natAdd b s'.succ ≠ Fin.natAdd b 0 := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          have hxz : xz (Fin.natAdd b s'.succ) = cast (congrArg L (hdzRs s').symm) (x_tail s') := by
            simp [xz]
          rw [thetaPrefix_natAdd, Fin.cons_succ, Function.update_of_ne hne, hxz,
            directSum_of_cast (hdzRs s').symm]
      rw [heq, ← directSum_of_cast hdzR0.symm v]
      exact hMb _ (mem_fil_cast F hdzR0.symm hv)
    choose Mb hMb using hcont
    refine ⟨(Finset.Icc 1 n).attach.sup fun i ↦ Finset.univ.sup fun σ ↦
      (Finset.range K₁).sup (Mb i σ), fun i σ b hb v hv ↦ hMb i σ b _ ?_⟩
    have hle1 : Mb i σ b ≤ (Finset.range K₁).sup (Mb i σ) := Finset.le_sup hb
    have hle2 : (Finset.range K₁).sup (Mb i σ) ≤
        Finset.univ.sup fun σ' ↦ (Finset.range K₁).sup (Mb i σ') :=
      Finset.le_sup (f := fun σ' ↦ (Finset.range K₁).sup (Mb i σ')) (Finset.mem_univ σ)
    have hle3 : (Finset.univ.sup fun σ' ↦ (Finset.range K₁).sup (Mb i σ')) ≤
        (Finset.Icc 1 n).attach.sup fun i' ↦ Finset.univ.sup fun σ' ↦
          (Finset.range K₁).sup (Mb i' σ') :=
      Finset.le_sup (f := fun i' ↦ Finset.univ.sup fun σ' ↦ (Finset.range K₁).sup (Mb i' σ'))
        (Finset.mem_attach _ i)
    exact F.antitone_succ _ (hle1.trans (hle2.trans hle3)) hv
  obtain ⟨M_in, hM_in⟩ := hM_in
  let K := K₁ + max K₁ (max (M_mc + 1) (M_in + 1))
  let rectTerm : ∀ i : { i // i ∈ Finset.Icc 1 n }, Equiv.Perm (Fin (i.1 + (n - i.1))) →
      ℕ → ℕ → ⨁ j : ℤ, L j := fun i σ a b ↦
    let p := i.1; let q := n - i.1
    let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
    let d' := d ∘ finCongr hpq; let x' := fun r ↦ x (finCongr hpq r)
    (koszulPermSign d' σ • (algebraMap ℚ R (a.factorial : ℚ)⁻¹ *
      algebraMap ℚ R (b.factorial : ℚ)⁻¹)) •
      A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons
        (A.op (a + p) (thetaPrefix θ a (fun r : Fin p ↦
          DirectSum.of L (d' (σ (Fin.castAdd q r))) (x' (σ (Fin.castAdd q r))))))
        (fun s : Fin q ↦
          DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))))
  have hjacobi_diff : ∀ i ∈ (Finset.Icc 1 n).attach, ∀ σ ∈ shuffles i.1 (n - i.1),
      let p := i.1; let q := n - i.1
      let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
      let d' := d ∘ finCongr hpq; let x' := fun r ↦ x (finCongr hpq r)
      (koszulPermSign d' σ • twistOp F θ (q + 1) (Fin.cons
        (twistOp F θ p (fun r ↦ DirectSum.of L (d' (σ (Fin.castAdd q r)))
          (x' (σ (Fin.castAdd q r)))))
        (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s)))))) m -
        (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, rectTerm i σ a b) m ∈ F.fil (M + 1) m := by
    intro i _ σ _ p q hpq d' x'
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp i.2).1
    let d_in : Fin p → ℤ := fun r ↦ d' (σ (Fin.castAdd q r))
    let x_in : ∀ r, L (d_in r) := fun r ↦ x' (σ (Fin.castAdd q r))
    let s_in : ℤ := (∑ r, d_in r) + 1
    let w_in : L s_in := twistHomOp F θ p d_in x_in
    let d_out : Fin (q + 1) → ℤ := Fin.cons s_in (fun s ↦ d' (σ (Fin.natAdd p s)))
    let x_out : ∀ t, L (d_out t) := Fin.cons w_in (fun s ↦ x' (σ (Fin.natAdd p s)))
    have htw_in : twistOp F θ p (fun r ↦ DirectSum.of L (d_in r) (x_in r)) =
        DirectSum.of L s_in w_in := by
      dsimp only [s_in]; simp [w_in]
    have htw_out : twistOp F θ (q + 1) (Fin.cons (DirectSum.of L s_in w_in)
          (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) =
        DirectSum.of L ((∑ t, d_out t) + 1) (twistHomOp F θ (q + 1) d_out x_out) := by
      have harg : Fin.cons (DirectSum.of L s_in w_in)
            (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s)))) =
          fun t ↦ DirectSum.of L (d_out t) (x_out t) := by
        funext t; refine Fin.cases rfl (fun _ ↦ rfl) t
      rw [harg]; simp
    rw [htw_in, htw_out]
    let degOut : ℤ := (∑ t, d_out t) + 1
    have hrect_hom : ∀ a b : ℕ, rectTerm i σ a b =
        (koszulPermSign d' σ • (algebraMap ℚ R (a.factorial : ℚ)⁻¹ *
          algebraMap ℚ R (b.factorial : ℚ)⁻¹)) •
          A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons
            (DirectSum.of L s_in
              ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in))
            (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s)))))) := by
      intro a b; dsimp only [rectTerm]
      have hin : A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r))) =
          DirectSum.of L s_in
            ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in) := by
        ext j; by_cases hj : j = s_in
        · subst hj; simp
        · rw [op_thetaPrefix_homogeneous θ d_in x_in j hj, DirectSum.of_eq_of_ne _ _ _ hj]
      rw [← hin]
    by_cases hm : m = degOut
    · subst hm
      let w_K : L s_in := ∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
        (A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in
      have hw_diff : w_in - w_K ∈ F.fil (M_in + 1) s_in :=
        twistHomOp_sub_sum_mem F θ hp1 d_in x_in M_in K fun a ha ↦
          thetaPrefix_mem_fil (n := M_in) F θ a d_in x_in s_in
            (by dsimp only [K, K₁] at ha; omega)
      have hsplit_rect : (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, rectTerm i σ a b) degOut =
          koszulPermSign d' σ • ∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
            (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_K)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s))))))) degOut := by
        rw [Finset.sum_comm, DirectSum.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [DirectSum.sum_apply]
        have hcons : thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_K)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s))))) =
            Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in 0)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s)))))) (Fin.natAdd b 0)
              (∑ a ∈ Finset.range K, (algebraMap ℚ R (a.factorial : ℚ)⁻¹) •
                DirectSum.of L s_in ((A.op (a + p) (thetaPrefix θ a
                  (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in)) := by
          rw [← thetaPrefix_update]; congr 1; funext s; refine Fin.cases ?_ (fun _ ↦ rfl) s
          simp only [Function.update_self, Fin.cons_zero, w_K, map_sum,
            ← DirectSum.lof_eq_of R ℤ L s_in, map_smul]
        rw [hcons]; simp_rw [hrect_hom]
        have hterm_upd : ∀ a : ℕ,
            (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in
                ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r))))
                  s_in))
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s))))))) =
            (A.op (b + (q + 1)) (Function.update (thetaPrefix θ b (Fin.cons
                (DirectSum.of L s_in 0)
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                  (x' (σ (Fin.natAdd p s)))))) (Fin.natAdd b 0)
              (DirectSum.of L s_in ((A.op (a + p) (thetaPrefix θ a
                (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in)))) := fun a ↦ by
          rw [← thetaPrefix_update]; congr 2; funext t; refine Fin.cases ?_ (fun _ ↦ rfl) t
          simp
        rw [MultilinearMap.map_update_sum]
        simp_rw [hterm_upd, MultilinearMap.map_update_smul, RingHom.id_apply,
          DirectSum.smul_apply, DirectSum.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [DirectSum.smul_apply, smul_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
          smul_eq_mul]
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul]
        congr 1; ring
      have hof_degOut : (DirectSum.of L ((∑ t, d_out t) + 1)
          (twistHomOp F θ (q + 1) d_out x_out)) degOut = twistHomOp F θ (q + 1) d_out x_out :=
        DirectSum.of_eq_same _ _
      rw [hsplit_rect, Units.smul_def, ← Int.cast_smul_eq_zsmul R, DirectSum.smul_apply,
        hof_degOut]
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have htw_eval : twistHomOp F θ (q + 1) d_out x_out -
            ∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
              (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_in)
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                  (x' (σ (Fin.natAdd p s))))))) degOut ∈ F.fil (M + 1) degOut := by
        have harg : (fun t ↦ DirectSum.of L (d_out t) (x_out t)) =
            Fin.cons (DirectSum.of L s_in w_in)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s)))) := by
          funext t; refine Fin.cases rfl (fun _ ↦ rfl) t
        have hmem := F.evalSeries_sub_sum_mem degOut
          (fun b ↦ algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
            (A.op (b + (q + 1)) (thetaPrefix θ b (fun t ↦ DirectSum.of L (d_out t) (x_out t))))
              degOut)
          (fun m' ↦ ⟨max F.index (m' + 1), fun b hb ↦
            thetaPrefix_mem_fil F θ b d_out x_out degOut (by omega)⟩)
          M K (fun b hb ↦ thetaPrefix_mem_fil F θ b d_out x_out degOut
            (by dsimp only [K, K₁] at hb; omega))
        simpa [twistHomOp_succ_apply, harg] using hmem
      have hdiff_K : (∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
            (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_in)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s))))))) degOut) -
          (∑ b ∈ Finset.range K, algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
            (A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_K)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s))))))) degOut) ∈ F.fil (M + 1) degOut := by
        rw [← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun b hb ↦ ?_
        rw [← smul_sub, ← DirectSum.sub_apply]
        refine Submodule.smul_mem _ _ ?_
        have hlin_sub : A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_in)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s)))))) -
            A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_K)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s)))))) =
            A.op (b + (q + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in (w_in - w_K))
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s)))
                (x' (σ (Fin.natAdd p s)))))) := by
          have hadd := (A.op (b + (q + 1))).map_update_add
            (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in 0)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))))
            (Fin.natAdd b 0) (DirectSum.of L s_in (w_in - w_K)) (DirectSum.of L s_in w_K)
          have h1 : Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in 0)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))))
              (Fin.natAdd b 0) (DirectSum.of L s_in (w_in - w_K) + DirectSum.of L s_in w_K) =
              thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_in)
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) := by
            rw [← map_add, sub_add_cancel, ← thetaPrefix_update]
            congr 1; funext t; refine Fin.cases (by simp) (fun _ ↦ by simp) t
          have h2 : Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in 0)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))))
              (Fin.natAdd b 0) (DirectSum.of L s_in (w_in - w_K)) =
              thetaPrefix θ b (Fin.cons (DirectSum.of L s_in (w_in - w_K))
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) := by
            rw [← thetaPrefix_update]
            congr 1; funext t; refine Fin.cases (by simp) (fun _ ↦ by simp) t
          have h3 : Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L s_in 0)
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))))
              (Fin.natAdd b 0) (DirectSum.of L s_in w_K) =
              thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_K)
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) := by
            rw [← thetaPrefix_update]
            congr 1; funext t; refine Fin.cases (by simp) (fun _ ↦ by simp) t
          rw [h1, h2, h3] at hadd; exact sub_eq_of_eq_add hadd
        rw [hlin_sub]
        by_cases hb1 : b < K₁
        · exact hM_in i σ b (Finset.mem_range.mpr hb1) (w_in - w_K) hw_diff
        · refine F.fil_le_of_le (Nat.succ_pos M) (b := b + (q + 1))
            (by dsimp only [K₁] at hb1; omega) degOut ?_
          have harg' : thetaPrefix θ b (Fin.cons (DirectSum.of L s_in (w_in - w_K))
                (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) =
              thetaPrefix θ b (fun t ↦ DirectSum.of L (d_out t)
                (Fin.cases (w_in - w_K) (fun s ↦ x' (σ (Fin.natAdd p s))) t)) := by
            congr 1; funext t; refine Fin.cases rfl (fun _ ↦ rfl) t
          rw [harg']
          let dx' : Fin (b + (q + 1)) → Σ j : ℤ, L j :=
            Fin.addCases (fun _ ↦ ⟨0, θ⟩)
              (fun t ↦ ⟨d_out t, Fin.cases (w_in - w_K) (fun s ↦ x' (σ (Fin.natAdd p s))) t⟩)
          have hL : ∀ k : Fin b, dx' (Fin.castAdd (q + 1) k) = ⟨0, θ⟩ := Fin.addCases_left
          have hR : ∀ t : Fin (q + 1), dx' (Fin.natAdd b t) =
              ⟨d_out t, Fin.cases (w_in - w_K) (fun s ↦ x' (σ (Fin.natAdd p s))) t⟩ :=
            Fin.addCases_right
          have harg'' : thetaPrefix θ b (fun t ↦ DirectSum.of L (d_out t)
                (Fin.cases (w_in - w_K) (fun s ↦ x' (σ (Fin.natAdd p s))) t)) =
              fun u ↦ DirectSum.of L (dx' u).1 (dx' u).2 := by
            funext u; refine Fin.addCases (fun k ↦ ?_) (fun t ↦ ?_) u
            · rw [thetaPrefix_castAdd, hL k]
            · rw [thetaPrefix_natAdd, hR t]
          rw [harg'']
          exact F.op_mem_fil (k := b + (q + 1)) (by dsimp only [K₁] at hb1; omega) _ _ degOut
      have heq := add_mem htw_eval hdiff_K
      rwa [sub_add_sub_cancel] at heq
    · have hLHS : (koszulPermSign d' σ • DirectSum.of L degOut
          (twistHomOp F θ (q + 1) d_out x_out)) m = 0 := by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, DirectSum.smul_apply,
          DirectSum.of_eq_of_ne _ _ _ hm, smul_zero]
      have hRHS : (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, rectTerm i σ a b) m = 0 := by
        rw [DirectSum.sum_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [DirectSum.sum_apply]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have harg : Fin.cons (DirectSum.of L s_in
              ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in))
              (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s)))) =
            fun t ↦ DirectSum.of L (d_out t) (Fin.cases
              ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in)
              (fun s ↦ x' (σ (Fin.natAdd p s))) t) := by
          funext t; refine Fin.cases rfl (fun _ ↦ rfl) t
        rw [hrect_hom a b, DirectSum.smul_apply, harg,
          op_thetaPrefix_homogeneous θ d_out _ m hm, smul_zero]
      rw [hLHS, hRHS, sub_zero]; exact zero_mem _
  have hrect_tri : ((∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, rectTerm i σ a b) m) -
      ((∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c,
        ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
          rectTerm i σ ab.1 ab.2) m) ∈ F.fil (M + 1) m := by
    rw [← neg_mem_iff, neg_sub]
    simp_rw [DirectSum.sum_apply]
    have hswap : (∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (rectTerm i σ a b) m) =
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
          ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1), (rectTerm i σ a b) m := by
      have hswap1 : ∀ i : { i // i ∈ Finset.Icc 1 n },
          (∑ σ ∈ shuffles i.1 (n - i.1), ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
            (rectTerm i σ a b) m) =
          ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ σ ∈ shuffles i.1 (n - i.1),
            (rectTerm i σ a b) m := fun i ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [hswap]
    refine sum_triangle_sub_rect_mem (F.fil (M + 1) m)
      (fun a b ↦ ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        (rectTerm i σ a b) m) K fun a b hab ↦ Submodule.sum_mem _ fun i _ ↦
        Submodule.sum_mem _ fun σ _ ↦ ?_
    dsimp only [rectTerm]
    rw [DirectSum.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    let p := i.1; let q := n - i.1
    let hpq : p + q = n := Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2
    let d' := d ∘ finCongr hpq; let x' := fun r ↦ x (finCongr hpq r)
    let d_in : Fin p → ℤ := fun r ↦ d' (σ (Fin.castAdd q r))
    let x_in : ∀ r, L (d_in r) := fun r ↦ x' (σ (Fin.castAdd q r))
    let s_in : ℤ := (∑ r, d_in r) + 1
    have hin : A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r))) =
        DirectSum.of L s_in
          ((A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in) := by
      ext j; by_cases hj : j = s_in
      · subst hj; simp
      · rw [op_thetaPrefix_homogeneous θ d_in x_in j hj, DirectSum.of_eq_of_ne _ _ _ hj]
    rw [hin]
    by_cases hb1 : b < K₁
    · have ha_ge : max F.index (M_in + 1) ≤ a + p := by dsimp only [K, K₁] at hb1 hab; omega
      have hw_mem : (A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r))))
          s_in ∈ F.fil (M_in + 1) s_in := by
        let dx_in : Fin (a + p) → Σ j : ℤ, L j :=
          Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d_in r, x_in r⟩)
        have hL : ∀ k : Fin a, dx_in (Fin.castAdd p k) = ⟨0, θ⟩ := Fin.addCases_left
        have hR : ∀ r : Fin p, dx_in (Fin.natAdd a r) = ⟨d_in r, x_in r⟩ := Fin.addCases_right
        have harg : thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)) =
            fun u ↦ DirectSum.of L (dx_in u).1 (dx_in u).2 := by
          funext u; refine Fin.addCases (fun k ↦ ?_) (fun r ↦ ?_) u
          · rw [thetaPrefix_castAdd, hL k]
          · rw [thetaPrefix_natAdd, hR r]
        rw [harg]
        exact F.fil_le_of_le (Nat.succ_pos M_in) (le_of_max_le_right ha_ge) s_in
          (F.op_mem_fil (le_of_max_le_left ha_ge) _ _ s_in)
      exact hM_in i σ b (Finset.mem_range.mpr hb1) _ hw_mem
    · have hb_ge : max F.index (M + 1) ≤ b + (q + 1) := by dsimp only [K₁] at hb1; omega
      refine F.fil_le_of_le (Nat.succ_pos M) (le_of_max_le_right hb_ge) m ?_
      let w_ap := (A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d_in r) (x_in r)))) s_in
      let dx_o : Fin (b + (q + 1)) → Σ j : ℤ, L j := Fin.addCases (fun _ ↦ ⟨0, θ⟩)
        (Fin.cons ⟨s_in, w_ap⟩ (fun s ↦ ⟨d' (σ (Fin.natAdd p s)), x' (σ (Fin.natAdd p s))⟩))
      have hL : ∀ k : Fin b, dx_o (Fin.castAdd (q + 1) k) = ⟨0, θ⟩ := Fin.addCases_left
      have hR0 : dx_o (Fin.natAdd b 0) = ⟨s_in, w_ap⟩ := Fin.addCases_right 0
      have hRs : ∀ s : Fin q, dx_o (Fin.natAdd b s.succ) =
          ⟨d' (σ (Fin.natAdd p s)), x' (σ (Fin.natAdd p s))⟩ := fun s ↦ Fin.addCases_right s.succ
      have harg : thetaPrefix θ b (Fin.cons (DirectSum.of L s_in w_ap)
            (fun s ↦ DirectSum.of L (d' (σ (Fin.natAdd p s))) (x' (σ (Fin.natAdd p s))))) =
          fun u ↦ DirectSum.of L (dx_o u).1 (dx_o u).2 := by
        funext u; refine Fin.addCases (fun k ↦ ?_) (fun t ↦ Fin.cases ?_ (fun s ↦ ?_) t) u
        · rw [thetaPrefix_castAdd, hL k]
        · rw [thetaPrefix_natAdd, Fin.cons_zero, hR0]
        · rw [thetaPrefix_natAdd, Fin.cons_succ, hRs s]
      rw [harg]; exact F.op_mem_fil (le_of_max_le_left hb_ge) _ _ m
  let mcTerm : ℕ → ℕ → ⨁ j : ℤ, L j := fun a b ↦
    algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
      A.op (b + (n + 1)) (thetaPrefix θ b (Fin.cons
        (DirectSum.of L 1 (algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
        (fun r ↦ DirectSum.of L (d r) (x r))))
  have hmc_eq : ∀ c : ℕ, (∑ ab ∈ Finset.antidiagonal c,
      ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        rectTerm i σ ab.1 ab.2) =
      -(∑ ab ∈ Finset.antidiagonal c, mcTerm ab.1 ab.2) := by
    intro c
    have hsplit : (∑ S : Finset (Fin (c + n)), subsetTerm (A := A) θ d x S) = 0 :=
      sum_subsetTerm_eq_zero θ hn d x
    rw [sum_powerset_split c n] at hsplit
    have hfib : (∑ S₁ : Finset (Fin c), ∑ S₂ : Finset (Fin n),
          subsetTerm (A := A) θ d x (splitFinset S₁ S₂)) =
        (∑ S₁ : Finset (Fin c), subsetTerm (A := A) θ d x (splitFinset S₁ ∅)) +
        ∑ p ∈ Finset.Icc 1 n, ∑ S₁ : Finset (Fin c),
          ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
            subsetTerm (A := A) θ d x (splitFinset S₁ S₂) := by
      have hn0 : ∀ S₁ : Finset (Fin c), (∑ S₂ : Finset (Fin n),
            subsetTerm (A := A) θ d x (splitFinset S₁ S₂)) =
          subsetTerm (A := A) θ d x (splitFinset S₁ ∅) +
          ∑ p ∈ Finset.Icc 1 n, ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
            subsetTerm (A := A) θ d x (splitFinset S₁ S₂) := fun S₁ ↦ by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S₂ : Finset (Fin n) ↦ S₂.card)
          (fun S₂ _ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S₂)))]
        have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        congr 1
        · have hf0 : (Finset.univ : Finset (Finset (Fin n))).filter (fun S₂ ↦ S₂.card = 0) =
              {∅} := by
            ext S₂; simp [Finset.card_eq_zero]
          rw [hf0, Finset.sum_singleton]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hfp : (Finset.univ : Finset (Finset (Fin n))).filter (fun S₂ ↦ S₂.card = p) =
              Finset.powersetCard p Finset.univ := by ext S₂; simp [Finset.mem_powersetCard]
          rw [hfp]
      simp_rw [hn0, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    have hnonempty_eq : algebraMap ℚ R (c.factorial : ℚ)⁻¹ •
        (∑ p ∈ Finset.Icc 1 n, ∑ S₁ : Finset (Fin c),
          ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
            subsetTerm (A := A) θ d x (splitFinset S₁ S₂)) =
        ∑ ab ∈ Finset.antidiagonal c,
          ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
            rectTerm i σ ab.1 ab.2 := by
      rw [Finset.smul_sum]
      have hterm_p : ∀ (p : ℕ) (hp : p ∈ Finset.Icc 1 n),
          algebraMap ℚ R (c.factorial : ℚ)⁻¹ • (∑ S₁ : Finset (Fin c),
            ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
              subsetTerm (A := A) θ d x (splitFinset S₁ S₂)) =
          ∑ ab ∈ Finset.antidiagonal c, ∑ σ ∈ shuffles p (n - p),
            rectTerm ⟨p, hp⟩ σ ab.1 ab.2 := fun p hp ↦ by
        have hfib1 : (∑ S₁ : Finset (Fin c),
              ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
                subsetTerm (A := A) θ d x (splitFinset S₁ S₂)) =
            ∑ a ∈ Finset.range (c + 1),
              ∑ S₁ ∈ Finset.powersetCard a (Finset.univ : Finset (Fin c)),
                ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
                  subsetTerm (A := A) θ d x (splitFinset S₁ S₂) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun S₁ : Finset (Fin c) ↦ S₁.card)
            (fun S₁ _ ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S₁)))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hf : (Finset.univ : Finset (Finset (Fin c))).filter (fun S₁ ↦ S₁.card = a) =
              Finset.powersetCard a Finset.univ := by ext S₁; simp [Finset.mem_powersetCard]
          rw [hf]
        rw [hfib1, Finset.smul_sum, finset_antidiagonal_eq_map_range c, Finset.sum_map]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [antidiagEmb_apply]
        have hac : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        let b := c - a
        have habc : a + b = c := Nat.add_sub_of_le hac
        rw [Finset.sum_congr rfl fun S₁ _ ↦
          (Finset.sum_attach (Finset.powersetCard p (Finset.univ : Finset (Fin n)))
            (fun S₂ ↦ subsetTerm (A := A) θ d x (splitFinset S₁ S₂))).symm]
        have hS₁ : ∀ S₁ ∈ Finset.powersetCard a (Finset.univ : Finset (Fin c)),
            ∀ (S₂ : { S₂ : Finset (Fin n) //
                S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)) }),
              subsetTerm (A := A) θ d x (splitFinset S₁ S₂.1) =
                (let hpq : p + (n - p) = n := Nat.add_sub_of_le (Finset.mem_Icc.mp hp).2
                let σ₂ := shuffleOfFinset (S₂.1.map (finCongr hpq.symm).toEmbedding)
                  (by simp [(Finset.mem_powersetCard.mp S₂.2).2])
                koszulPermSign (d ∘ finCongr hpq) σ₂ •
                  A.op (b + ((n - p) + 1)) (thetaPrefix θ b (Fin.cons
                    (A.op (a + p) (thetaPrefix θ a (fun r : Fin p ↦
                      DirectSum.of L (d (finCongr hpq (σ₂ (Fin.castAdd (n - p) r))))
                        (x (finCongr hpq (σ₂ (Fin.castAdd (n - p) r)))))))
                    (fun s : Fin (n - p) ↦
                      DirectSum.of L (d (finCongr hpq (σ₂ (Fin.natAdd p s))))
                        (x (finCongr hpq (σ₂ (Fin.natAdd p s)))))))) := by
          have hsub_card : ∀ (a' b' p' : ℕ) (S₁ : Finset (Fin c)) (S₂ : Finset (Fin n))
              (ha' : S₁.card = a') (hb' : c - a' = b') (hp' : S₂.card = p'),
              let hn : p' + (n - p') = n :=
                Nat.add_sub_of_le (by subst hp'; simpa using Finset.card_le_univ S₂)
              let σ₂ := shuffleOfFinset (S₂.map (finCongr hn.symm).toEmbedding) (by simp [hp'])
              subsetTerm (A := A) θ d x (splitFinset S₁ S₂) =
                koszulPermSign (d ∘ finCongr hn) σ₂ •
                  A.op (b' + ((n - p') + 1)) (thetaPrefix θ b' (Fin.cons
                    (A.op (a' + p') (thetaPrefix θ a' (fun r : Fin p' ↦
                      DirectSum.of L (d (finCongr hn (σ₂ (Fin.castAdd (n - p') r))))
                        (x (finCongr hn (σ₂ (Fin.castAdd (n - p') r)))))))
                    (fun s : Fin (n - p') ↦
                      DirectSum.of L (d (finCongr hn (σ₂ (Fin.natAdd p' s))))
                        (x (finCongr hn (σ₂ (Fin.natAdd p' s))))))) := by
            rintro a' b' p' S₁ S₂ rfl rfl rfl
            exact subsetTerm_splitFinset (A := A) θ d x S₁ S₂
          intro S₁ h₁ S₂
          exact hsub_card a b p S₁ S₂.1
            (Finset.mem_powersetCard.mp h₁).2 rfl (Finset.mem_powersetCard.mp S₂.2).2
        rw [Finset.sum_congr rfl fun S₁ h₁ ↦ Finset.sum_congr rfl fun S₂ _ ↦ hS₁ S₁ h₁ S₂]
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul R]
        have hcoeff : algebraMap ℚ R (c.factorial : ℚ)⁻¹ * (c.choose a : R) =
            algebraMap ℚ R (a.factorial : ℚ)⁻¹ * algebraMap ℚ R (b.factorial : ℚ)⁻¹ := by
          rw [mul_comm, ← habc, choose_mul_invFact a b]
        rw [smul_smul, hcoeff]
        have hpq : p + (n - p) = n := Nat.add_sub_of_le (Finset.mem_Icc.mp hp).2
        let term : Equiv.Perm (Fin (p + (n - p))) → ⨁ j : ℤ, L j := fun σ₂ ↦
          (koszulPermSign (d ∘ finCongr hpq) σ₂ • (algebraMap ℚ R (a.factorial : ℚ)⁻¹ *
            algebraMap ℚ R (b.factorial : ℚ)⁻¹)) •
            A.op (b + ((n - p) + 1)) (thetaPrefix θ b (Fin.cons
              (A.op (a + p) (thetaPrefix θ a (fun r : Fin p ↦
                DirectSum.of L (d (finCongr hpq (σ₂ (Fin.castAdd (n - p) r))))
                  (x (finCongr hpq (σ₂ (Fin.castAdd (n - p) r)))))))
              (fun s : Fin (n - p) ↦
                DirectSum.of L (d (finCongr hpq (σ₂ (Fin.natAdd p s))))
                  (x (finCongr hpq (σ₂ (Fin.natAdd p s)))))))
        have hbij := sum_shuffles_eq_powersetCard p (n - p) term
        rw [Finset.smul_sum]
        rw [show (∑ σ ∈ shuffles p (n - p), rectTerm ⟨p, hp⟩ σ a b) =
            ∑ σ₂ ∈ shuffles p (n - p), term σ₂ from rfl]
        rw [hbij]
        refine Finset.sum_bij (fun S₂ _ ↦ ⟨S₂.1.map (finCongr hpq.symm).toEmbedding,
            Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp S₂.2).2]⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun S₁ _ S₂ _ h ↦ Subtype.ext <| by
            have := congrArg (Finset.map (finCongr hpq).toEmbedding ∘ Subtype.val) h
            simpa [Finset.map_map] using this)
          (fun ⟨T, hT⟩ _ ↦ ⟨⟨T.map (finCongr hpq).toEmbedding,
            Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hT).2]⟩⟩,
            Finset.mem_attach _ _, Subtype.ext (by ext u; simp)⟩)
          fun ⟨S₂, hS₂⟩ _ ↦ by
            dsimp only [term]
            rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul,
              Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_eq_mul, mul_comm]
      calc ∑ p ∈ Finset.Icc 1 n, algebraMap ℚ R (c.factorial : ℚ)⁻¹ •
            (∑ S₁ : Finset (Fin c),
              ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
                subsetTerm (A := A) θ d x (splitFinset S₁ S₂))
        _ = ∑ p ∈ (Finset.Icc 1 n).attach, ∑ ab ∈ Finset.antidiagonal c,
              ∑ σ ∈ shuffles p.1 (n - p.1), rectTerm p σ ab.1 ab.2 := by
            rw [← Finset.sum_attach (Finset.Icc 1 n) fun p ↦
              algebraMap ℚ R (c.factorial : ℚ)⁻¹ •
                (∑ S₁ : Finset (Fin c),
                  ∑ S₂ ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
                    subsetTerm (A := A) θ d x (splitFinset S₁ S₂))]
            refine Finset.sum_congr rfl fun p _ ↦ hterm_p p.1 p.2
        _ = _ := by rw [Finset.sum_comm]
    have heq0 : algebraMap ℚ R (c.factorial : ℚ)⁻¹ •
          ∑ S₁ : Finset (Fin c), subsetTerm (A := A) θ d x (splitFinset S₁ ∅) =
        ∑ ab ∈ Finset.antidiagonal c, mcTerm ab.1 ab.2 := by
      have hfib0 : (∑ S₁ : Finset (Fin c), subsetTerm (A := A) θ d x (splitFinset S₁ ∅)) =
          ∑ a ∈ Finset.range (c + 1), ∑ S₁ ∈ Finset.powersetCard a (Finset.univ : Finset (Fin c)),
            subsetTerm (A := A) θ d x (splitFinset S₁ ∅) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S₁ : Finset (Fin c) ↦ S₁.card)
          (fun S₁ _ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S₁)))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hf : (Finset.univ : Finset (Finset (Fin c))).filter (fun S₁ ↦ S₁.card = a) =
            Finset.powersetCard a Finset.univ := by ext S₁; simp [Finset.mem_powersetCard]
        rw [hf]
      rw [hfib0, Finset.smul_sum, finset_antidiagonal_eq_map_range c, Finset.sum_map]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [antidiagEmb_apply]
      have hac : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hS₁ : ∀ S₁ ∈ Finset.powersetCard a (Finset.univ : Finset (Fin c)),
          subsetTerm (A := A) θ d x (splitFinset S₁ ∅) =
            A.op ((c - a) + (n + 1)) (thetaPrefix θ (c - a) (Fin.cons
              (A.op a (fun _ ↦ DirectSum.of L 0 θ))
              (fun r ↦ DirectSum.of L (d r) (x r)))) := fun S₁ h₁ ↦ by
        rw [subsetTerm_splitFinset_empty_right θ d x S₁, (Finset.mem_powersetCard.mp h₁).2]
      rw [Finset.sum_congr rfl hS₁, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm]
      have habc : a + (c - a) = c := Nat.add_sub_of_le hac
      rw [← habc, choose_mul_invFact a (c - a), Nat.add_sub_cancel_left]
      have hin : A.op a (fun _ : Fin a ↦ DirectSum.of L 0 θ) =
          DirectSum.of L 1 ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1) := by
        cases a with
        | zero => simp [A.op_zero]
        | succ a' =>
          ext j; by_cases hj : j = 1
          · subst hj; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hj]
            exact A.op_homogeneous (a' + 1) (fun _ ↦ 0) (fun _ ↦ θ) j (by simpa using hj)
      rw [hin]
      have hpush : algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          A.op ((c - a) + (n + 1)) (thetaPrefix θ (c - a) (Fin.cons
            (DirectSum.of L 1 ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
            (fun r ↦ DirectSum.of L (d r) (x r)))) =
          A.op ((c - a) + (n + 1)) (thetaPrefix θ (c - a) (Fin.cons
            (DirectSum.of L 1 (algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
              (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
            (fun r ↦ DirectSum.of L (d r) (x r)))) := by
        have hcons : thetaPrefix θ (c - a) (Fin.cons (DirectSum.of L 1
              (algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
              (fun r ↦ DirectSum.of L (d r) (x r))) =
            Function.update (thetaPrefix θ (c - a) (Fin.cons (DirectSum.of L 1
                ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
                (fun r ↦ DirectSum.of L (d r) (x r)))) (Fin.natAdd (c - a) 0)
              (algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
                DirectSum.of L 1 ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1)) := by
          rw [← thetaPrefix_update]; congr 1; ext s; refine Fin.cases ?_ (fun _ ↦ rfl) s
          simp [← DirectSum.lof_eq_of R ℤ L, map_smul]
        rw [hcons, MultilinearMap.map_update_smul, RingHom.id_apply,
          Function.update_eq_self_iff.mpr (by rw [thetaPrefix_natAdd, Fin.cons_zero])]
      rw [mul_smul, smul_comm (algebraMap ℚ R (a.factorial : ℚ)⁻¹), hpush]
    have hzero : (∑ ab ∈ Finset.antidiagonal c, mcTerm ab.1 ab.2) +
        ∑ ab ∈ Finset.antidiagonal c, ∑ i ∈ (Finset.Icc 1 n).attach,
          ∑ σ ∈ shuffles i.1 (n - i.1), rectTerm i σ ab.1 ab.2 = 0 := by
      rw [← heq0, ← hnonempty_eq, ← smul_add, ← hfib, hsplit, smul_zero]
    exact eq_neg_of_add_eq_zero_right hzero
  have hmc_rect : (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (mcTerm a b) m) ∈
      F.fil (M + 1) m := by
    rw [Finset.sum_comm]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hb : b < K₁
    · let S_mc : L 1 := ∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
          (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1
      have hS_mem : S_mc ∈ F.fil (M_mc + 1) 1 := by
        have hmc_zero : F.maurerCartanCurvature θ = 0 := (F.isMaurerCartan_iff θ).mp hθ
        have heval := F.evalSeries_sub_sum_mem 1
          (fun a ↦ algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1)
          (fun m' ↦ ⟨max F.index (m' + 1), fun a ha ↦ Submodule.smul_mem _ _ <|
            F.fil_le_of_le (Nat.succ_pos m') (le_of_max_le_right ha) 1 <|
              F.op_mem_fil (le_of_max_le_left ha) (fun _ ↦ 0) (fun _ ↦ θ) 1⟩)
          M_mc K (fun a ha ↦ Submodule.smul_mem _ _ <|
            F.fil_le_of_le (Nat.succ_pos M_mc) (by dsimp only [K] at ha; omega) 1 <|
              F.op_mem_fil (by dsimp only [K] at ha; omega) (fun _ ↦ 0) (fun _ ↦ θ) 1)
        rw [← F.maurerCartanCurvature_def θ] at heval
        rw [hmc_zero, zero_sub, neg_mem_iff] at heval; exact heval
      have hsum_mc : (∑ a ∈ Finset.range K, (mcTerm a b) m) =
          algebraMap ℚ R (b.factorial : ℚ)⁻¹ •
            (A.op (b + (n + 1)) (thetaPrefix θ b (Fin.cons (DirectSum.of L 1 S_mc)
              (fun r ↦ DirectSum.of L (d r) (x r))))) m := by
        have hcons : thetaPrefix θ b (Fin.cons (DirectSum.of L 1 S_mc)
              (fun r ↦ DirectSum.of L (d r) (x r))) =
            Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L 1 0)
              (fun r ↦ DirectSum.of L (d r) (x r)))) (Fin.natAdd b 0)
              (∑ a ∈ Finset.range K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
                DirectSum.of L 1 ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1)) := by
          rw [← thetaPrefix_update]; congr 1; ext s; refine Fin.cases ?_ (fun _ ↦ rfl) s
          simp [S_mc, map_sum, ← DirectSum.lof_eq_of R ℤ L, map_smul]
        have hupd : ∀ a : ℕ, thetaPrefix θ b (Fin.cons
              (DirectSum.of L 1 (algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
                (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1))
              (fun r ↦ DirectSum.of L (d r) (x r))) =
            Function.update (thetaPrefix θ b (Fin.cons (DirectSum.of L 1 0)
              (fun r ↦ DirectSum.of L (d r) (x r)))) (Fin.natAdd b 0)
              (algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
                DirectSum.of L 1 ((A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1)) := fun a ↦ by
          rw [← thetaPrefix_update]; congr 1; ext s; refine Fin.cases ?_ (fun _ ↦ rfl) s
          simp [← DirectSum.lof_eq_of R ℤ L, map_smul]
        rw [hcons, MultilinearMap.map_update_sum, DirectSum.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [mcTerm]; rw [hupd a, DirectSum.smul_apply]
      rw [hsum_mc]
      exact Submodule.smul_mem _ _ (hM_mc b (Finset.mem_range.mpr hb) S_mc hS_mem)
    · refine Submodule.sum_mem _ fun a _ ↦ ?_
      dsimp only [mcTerm]; rw [DirectSum.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      have hb_ge : max F.index (M + 1) ≤ b + (n + 1) := by dsimp [K₁] at hb; omega
      refine F.fil_le_of_le (Nat.succ_pos M) (le_of_max_le_right hb_ge) m ?_
      let w_a := algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1
      let dx_o : Fin (b + (n + 1)) → Σ j : ℤ, L j :=
        Fin.addCases (fun _ ↦ ⟨0, θ⟩) (Fin.cons ⟨1, w_a⟩ (fun r ↦ ⟨d r, x r⟩))
      have hL : ∀ k : Fin b, dx_o (Fin.castAdd (n + 1) k) = ⟨0, θ⟩ := Fin.addCases_left
      have hR0 : dx_o (Fin.natAdd b 0) = ⟨1, w_a⟩ := Fin.addCases_right 0
      have hRr : ∀ r : Fin n, dx_o (Fin.natAdd b r.succ) = ⟨d r, x r⟩ := fun r ↦
        Fin.addCases_right r.succ
      have harg : thetaPrefix θ b (Fin.cons (DirectSum.of L 1 w_a)
            (fun r ↦ DirectSum.of L (d r) (x r))) =
          fun u ↦ DirectSum.of L (dx_o u).1 (dx_o u).2 := by
        funext u; refine Fin.addCases (fun k ↦ ?_) (fun t ↦ Fin.cases ?_ (fun r ↦ ?_) t) u
        · rw [thetaPrefix_castAdd, hL k]
        · rw [thetaPrefix_natAdd, Fin.cons_zero, hR0]
        · rw [thetaPrefix_natAdd, Fin.cons_succ, hRr r]
      rw [harg]; exact F.op_mem_fil (le_of_max_le_left hb_ge) _ _ m
  have hmc_tri : (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c, (mcTerm ab.1 ab.2) m) ∈
      F.fil (M + 1) m := by
    have hdiff := sum_triangle_sub_rect_mem (F.fil (M + 1) m) (fun a b ↦ (mcTerm a b) m) K
      fun a b hab ↦ by
        dsimp only [mcTerm]; rw [DirectSum.smul_apply]
        refine Submodule.smul_mem _ _ ?_
        by_cases hb : b < K₁
        · have ha : max F.index (M_mc + 1) ≤ a := by dsimp only [K₁, K] at hb hab; omega
          have hw_mem : algebraMap ℚ R (a.factorial : ℚ)⁻¹ •
              (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1 ∈ F.fil (M_mc + 1) 1 :=
            Submodule.smul_mem _ _ <| F.fil_le_of_le (Nat.succ_pos M_mc)
              (le_of_max_le_right ha) 1 <| F.op_mem_fil (le_of_max_le_left ha) (fun _ ↦ 0)
              (fun _ ↦ θ) 1
          exact hM_mc b (Finset.mem_range.mpr hb) _ hw_mem
        · have hb_ge : max F.index (M + 1) ≤ b + (n + 1) := by dsimp [K₁] at hb; omega
          refine F.fil_le_of_le (Nat.succ_pos M) (le_of_max_le_right hb_ge) m ?_
          let w_a := algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op a (fun _ ↦ DirectSum.of L 0 θ)) 1
          let dx_o : Fin (b + (n + 1)) → Σ j : ℤ, L j :=
            Fin.addCases (fun _ ↦ ⟨0, θ⟩) (Fin.cons ⟨1, w_a⟩ (fun r ↦ ⟨d r, x r⟩))
          have hL : ∀ k : Fin b, dx_o (Fin.castAdd (n + 1) k) = ⟨0, θ⟩ := Fin.addCases_left
          have hR0 : dx_o (Fin.natAdd b 0) = ⟨1, w_a⟩ := Fin.addCases_right 0
          have hRr : ∀ r : Fin n, dx_o (Fin.natAdd b r.succ) = ⟨d r, x r⟩ := fun r ↦
            Fin.addCases_right r.succ
          have harg : thetaPrefix θ b (Fin.cons (DirectSum.of L 1 w_a)
                (fun r ↦ DirectSum.of L (d r) (x r))) =
              fun u ↦ DirectSum.of L (dx_o u).1 (dx_o u).2 := by
            funext u; refine Fin.addCases (fun k ↦ ?_) (fun t ↦ Fin.cases ?_ (fun r ↦ ?_) t) u
            · rw [thetaPrefix_castAdd, hL k]
            · rw [thetaPrefix_natAdd, Fin.cons_zero, hR0]
            · rw [thetaPrefix_natAdd, Fin.cons_succ, hRr r]
          rw [harg]; exact F.op_mem_fil (le_of_max_le_left hb_ge) _ _ m
    have hadd := add_mem hdiff hmc_rect
    simpa [sub_add_cancel] using hadd
  have htri_all : (∑ c ∈ Finset.range (2 * K), ∑ ab ∈ Finset.antidiagonal c,
      ∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        rectTerm i σ ab.1 ab.2) m ∈ F.fil (M + 1) m := by
    have hneg : ∀ u : ⨁ j : ℤ, L j, (-u) m = -(u m) := fun _ ↦ rfl
    simp_rw [hmc_eq, Finset.sum_neg_distrib, hneg, DirectSum.sum_apply]
    exact Submodule.neg_mem _ hmc_tri
  have hsum_diff : (∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        koszulPermSign (d ∘ finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)) σ •
          twistOp F θ (n - i.1 + 1) (Fin.cons
            (twistOp F θ i.1 (fun r ↦ DirectSum.of L
              (d (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)
                (σ (Fin.castAdd (n - i.1) r))))
              (x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)
                (σ (Fin.castAdd (n - i.1) r))))))
            (fun s ↦ DirectSum.of L
              (d (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)
                (σ (Fin.natAdd i.1 s))))
              (x (finCongr (Nat.add_sub_of_le (Finset.mem_Icc.mp i.2).2)
                (σ (Fin.natAdd i.1 s))))))) m -
      (∑ i ∈ (Finset.Icc 1 n).attach, ∑ σ ∈ shuffles i.1 (n - i.1),
        ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, rectTerm i σ a b) m ∈ F.fil (M + 1) m := by
    simp_rw [DirectSum.sum_apply, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun σ hσ ↦ ?_
    simpa [DirectSum.sum_apply] using hjacobi_diff i hi σ hσ
  have hcomb := add_mem (add_mem hsum_diff hrect_tri) htri_all
  simp only [sub_add_sub_cancel, sub_add_cancel] at hcomb
  simpa [jacobiSummand_def] using hcomb

/-- Getzler's **twisted $L_\infty[1]$-algebra** $A^\theta$ associated to a Maurer--Cartan element
$\theta \in L_0$ of a weakly filtered $L_\infty[1]$-algebra `(A, F)`. -/
noncomputable def WeakFiltration.twist [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) : Algebra R L where
  op := twistOp F θ
  op_zero := multilinearMap_ext_of fun d _ ↦ by simp
  op_homogeneous k d x m hm := by
    change (twistOp F θ k (fun r ↦ DirectSum.of L (d r) (x r))) m = 0
    rw [twistOp_of]; simp [DirectSum.of_eq_of_ne _ _ _ hm]
  op_symm k d x σ := by
    change twistOp F θ k (fun r ↦ DirectSum.of L ((d ∘ σ) r) (x (σ r))) =
      koszulPermSign d σ • twistOp F θ k (fun r ↦ DirectSum.of L (d r) (x r))
    rw [twistOp_of, twistOp_of]
    exact twist_symm F θ k d x σ
  jacobi _ hn d x := twist_jacobi F θ hθ hn d x

@[simp]
theorem WeakFiltration.twist_op [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (hθ : F.IsMaurerCartan θ) :
    (F.twist θ hθ).op = twistOp F θ := by rfl

end Twisting

end LInfinity
