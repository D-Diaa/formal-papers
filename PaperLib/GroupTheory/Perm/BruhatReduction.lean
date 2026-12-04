module

public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Perm.Bruhat
public import PaperLib.GroupTheory.Perm.BruhatTableau
public import Mathlib.Algebra.Group.Subgroup.Lattice

import Mathlib.Tactic.Group

/-!
# Type-`A` Coatom Generation, Restricted Tableau Criterion, and Interval Reduction

Reusable Layer 3 Bruhat-order infrastructure for `Equiv.Perm (Fin n)` with
`TauCeti.permCoxeterSystem n`: coatom and atom subgroup generation on closed Bruhat intervals, the
restricted tableau criterion on subsets where two permutations agree, and order-preserving interval
reduction modulo fixed positions.

## Main declarations

- `Equiv.Perm.closure_coatom_mul_inv_eq`, `Equiv.Perm.mul_inv_mem_closure_coatom`,
  `Equiv.Perm.closure_inv_mul_atom_eq`, `Equiv.Perm.inv_mul_mem_closure_atom`: coatom and atom
  transposition generation for closed Bruhat intervals in `S_n`.
- `Equiv.Perm.restrictedPrefixImage`, `Equiv.Perm.RestrictedTableauLE`,
  `Equiv.Perm.bruhatLE_iff_forall_rank_of_eqOn`, `Equiv.Perm.bruhatLE_iff_restrictedTableauLE`,
  `Equiv.Perm.exists_mul_swap_bruhatLE_of_rank_lt`: restricted tableau criterion and rank-step
  transposition lemma.
- `Equiv.Perm.bruhatIntervalFix`, `Equiv.Perm.isReducedBruhatInterval`, `Equiv.Perm.reducePerm`,
  `Equiv.Perm.expandPerm`, `Equiv.Perm.reducePerm_bruhatLE_iff`,
  `Equiv.Perm.reduceBruhatIntervalOrderIso`, `Equiv.Perm.isReducedBruhatInterval_reducePerm`,
  `Equiv.Perm.bruhatCovBy_reducePerm`, `Equiv.Perm.length_sub_reducePerm_eq`: Bruhat interval fixed
  positions, reduction/expansion maps, canonical interval order isomorphism, and length/cover
  preservation.
-/

@[expose] public section

open TauCeti

namespace Equiv.Perm

local notation "PCS" => permCoxeterSystem

/-! ### Section 1: Coatom and Atom Generation in Symmetric-Group Bruhat Intervals -/

section CoatomAtomGeneration

variable {n : ℕ}

private theorem swap_mem_closure_of_swap_mul_eq_swap_mul {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (heq : Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ = Equiv.swap a₃ b₃ * Equiv.swap a₄ b₄)
    (hne24 : Equiv.swap a₂ b₂ ≠ Equiv.swap a₄ b₄) :
    Equiv.swap a₁ b₁ ∈
      Subgroup.closure ({Equiv.swap a₂ b₂, Equiv.swap a₄ b₄} : Set (Perm (Fin n))) := by
  set H := Subgroup.closure ({Equiv.swap a₂ b₂, Equiv.swap a₄ b₄} : Set (Perm (Fin n)))
  have ht₂H : Equiv.swap a₂ b₂ ∈ H := Subgroup.subset_closure (by simp)
  have ht₄H : Equiv.swap a₄ b₄ ∈ H := Subgroup.subset_closure (by simp)
  by_cases h14 : Equiv.swap a₁ b₁ = Equiv.swap a₄ b₄; · rwa [h14]
  by_cases h12 : Equiv.swap a₁ b₁ = Equiv.swap a₂ b₂; · rwa [h12]
  have hmove : ∀ x, Equiv.swap a₁ b₁ x ≠ x → (x = a₂ ∨ x = b₂) ∨ (x = a₄ ∨ x = b₄) := fun x hx ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨⟨hxa₂, hxb₂⟩, ⟨hxa₄, hxb₄⟩⟩ := hnot
    have ht₁₃ : Equiv.swap a₁ b₁ x = Equiv.swap a₃ b₃ x := by
      simpa [mul_apply, Equiv.swap_apply_of_ne_of_ne hxa₂ hxb₂,
        Equiv.swap_apply_of_ne_of_ne hxa₄ hxb₄] using DFunLike.congr_fun heq x
    have hsw : ∀ {a b}, Equiv.swap a b x = Equiv.swap a₁ b₁ x →
        Equiv.swap a b = Equiv.swap x (Equiv.swap a₁ b₁ x) := fun {a b} hab ↦ by
      by_cases hxa : x = a; · subst hxa; rw [Equiv.swap_apply_left] at hab; rw [hab]
      by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right] at hab; rw [hab, Equiv.swap_comm]
      exact absurd (hab.symm.trans (Equiv.swap_apply_of_ne_of_ne hxa hxb)) hx
    exact hne24 (mul_left_cancel (((hsw rfl).trans (hsw ht₁₃.symm).symm) ▸ heq))
  have ha₁ := hmove a₁ (by simp [h1.symm]); have hb₁ := hmove b₁ (by simp [h1])
  have htriple : ∀ (x y z : Fin n), Equiv.swap x y ∈ H → Equiv.swap y z ∈ H →
      (∀ w, (w = a₂ ∨ w = b₂) ∨ (w = a₄ ∨ w = b₄) → w = x ∨ w = y ∨ w = z) →
      Equiv.swap a₁ b₁ ∈ H := fun x y z hxyH hyzH hsub ↦ by
    have hxzH : Equiv.swap x z ∈ H := by
      by_cases hxy : x = y; · rwa [hxy]
      by_cases hyz : y = z; · rwa [← hyz]
      by_cases hxz : x = z; · subst hxz; rw [Equiv.swap_self]; exact one_mem H
      rw [show Equiv.swap x z = Equiv.swap x y * Equiv.swap y z * Equiv.swap x y by
        ext w; simp only [mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all]
      exact mul_mem (mul_mem hxyH hyzH) hxyH
    rcases hsub a₁ ha₁ with rfl | rfl | rfl <;> rcases hsub b₁ hb₁ with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h1 | exact hxyH | exact hyzH | exact hxzH | rwa [Equiv.swap_comm]
  by_cases hdisj : a₂ ≠ a₄ ∧ a₂ ≠ b₄ ∧ b₂ ≠ a₄ ∧ b₂ ≠ b₄
  · exfalso; obtain ⟨h24a, h24b, h24c, h24d⟩ := hdisj
    have hcontra : ∀ {u v}, (u = a₂ ∨ u = b₂) → (v = a₄ ∨ v = b₄) →
        Equiv.swap a₁ b₁ = Equiv.swap u v → False := fun {u v} hu hv ht₁uv ↦ by
      set u' := Equiv.swap a₂ b₂ u
      have hu'_or : u' = a₂ ∨ u' = b₂ := by rcases hu with rfl | rfl <;> simp [u']
      have hu'ne : u' ≠ u := by rcases hu with rfl | rfl <;> simp [u', h2, h2.symm]
      have hu'nv : u' ≠ v := by
        rcases hu'_or with h | h <;> rcases hv with rfl | rfl <;> rw [h] <;> assumption
      have ht₄ : ∀ {w}, (w = a₂ ∨ w = b₂) → Equiv.swap a₄ b₄ w = w := fun hw ↦ by
        rcases hw with rfl | rfl
        exacts [Equiv.swap_apply_of_ne_of_ne h24a h24b, Equiv.swap_apply_of_ne_of_ne h24c h24d]
      have ht₃u : Equiv.swap a₃ b₃ u = u' := by
        have h := DFunLike.congr_fun heq u; simp only [mul_apply, ht₄ hu, ht₁uv] at h
        rw [show Equiv.swap a₂ b₂ u = u' from rfl, Equiv.swap_apply_of_ne_of_ne hu'ne hu'nv] at h
        exact h.symm
      have ht₃u' : Equiv.swap a₃ b₃ u' = v := by
        have h := DFunLike.congr_fun heq u'
        simp only [mul_apply, ht₄ hu'_or, ht₁uv, show Equiv.swap a₂ b₂ u' = u by simp [u'],
          Equiv.swap_apply_left] at h; exact h.symm
      have huv : u = v := (by rw [← ht₃u]; simp : Equiv.swap a₃ b₃ u' = u).symm.trans ht₃u'
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd huv (by assumption)
    rcases ha₁ with ha2 | ha4 <;> rcases hb₁ with hb2 | hb4
    · rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      exacts [h1 rfl, h12 rfl, h12 (Equiv.swap_comm _ _), h1 rfl]
    · exact hcontra ha2 hb4 rfl
    · exact hcontra hb2 ha4 (Equiv.swap_comm _ _)
    · rcases ha4 with rfl | rfl <;> rcases hb4 with rfl | rfl
      exacts [h1 rfl, h14 rfl, h14 (Equiv.swap_comm _ _), h1 rfl]
  · have h4 : a₂ = a₄ ∨ a₂ = b₄ ∨ b₂ = a₄ ∨ b₂ = b₄ := by tauto
    have hsw : ∀ {x y : Fin n}, Equiv.swap x y ∈ H → Equiv.swap y x ∈ H :=
      fun h ↦ by rwa [Equiv.swap_comm]
    rcases h4 with rfl | rfl | rfl | rfl
    exacts [htriple b₂ a₂ b₄ (hsw ht₂H) ht₄H (by rintro _ ((rfl | rfl) | (rfl | rfl)) <;> simp),
      htriple b₂ a₂ a₄ (hsw ht₂H) (hsw ht₄H) (by rintro _ ((rfl | rfl) | (rfl | rfl)) <;> simp),
      htriple a₂ b₂ b₄ ht₂H ht₄H (by rintro _ ((rfl | rfl) | (rfl | rfl)) <;> simp),
      htriple a₂ b₂ a₄ ht₂H (hsw ht₄H) (by rintro _ ((rfl | rfl) | (rfl | rfl)) <;> simp)]

private theorem exists_coatom_of_bruhatLE_lt {x y : Perm (Fin n)}
    (hxy : (PCS n).BruhatLE x y) (hne : x ≠ y) :
    ∃ c, (PCS n).BruhatLE x c ∧ (PCS n).BruhatCovBy c y :=
  let ⟨c, hxc, hcy, hlen⟩ := hxy.exists_bruhatStep_of_ne hne
  ⟨c, hxc, (PCS n).bruhatCovBy_iff.mpr ⟨hcy.bruhatLE, hlen⟩⟩

private theorem bruhatCovBy_mul_revPerm_iff {a b : Perm (Fin n)} :
    (PCS n).BruhatCovBy (b * Fin.revPerm) (a * Fin.revPerm) ↔ (PCS n).BruhatCovBy a b := by
  rw [(PCS n).bruhatCovBy_iff, (PCS n).bruhatCovBy_iff, bruhatLE_mul_revPerm_iff,
    permCoxeterSystem_length_mul_revPerm, permCoxeterSystem_length_mul_revPerm]
  have := permCoxeterSystem_length_le_choose_two a; have := permCoxeterSystem_length_le_choose_two b
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

private theorem exists_atom_of_bruhatLE_lt {x y : Perm (Fin n)}
    (hxy : (PCS n).BruhatLE x y) (hne : x ≠ y) :
    ∃ a, (PCS n).BruhatCovBy x a ∧ (PCS n).BruhatLE a y := by
  obtain ⟨c, hyc, hcx⟩ := exists_coatom_of_bruhatLE_lt (bruhatLE_mul_revPerm_iff.mpr hxy)
    (fun h ↦ hne (mul_right_cancel h).symm)
  have hc : c = (c * Fin.revPerm) * Fin.revPerm := by ext i; simp
  exact ⟨c * Fin.revPerm, bruhatCovBy_mul_revPerm_iff.mp (hc ▸ hcx),
    bruhatLE_mul_revPerm_iff.mp (hc ▸ hyc)⟩

private theorem exists_diamond_other_coatom {d c y : Perm (Fin n)}
    (hdc : (PCS n).BruhatCovBy d c) (hcy : (PCS n).BruhatCovBy c y) :
    ∃ c', c' ≠ c ∧ (PCS n).BruhatCovBy d c' ∧ (PCS n).BruhatCovBy c' y := by
  have hcard := card_openBruhatInterval_eq_two (hdc.bruhatLE.trans hcy.bruhatLE)
    (by have := hdc.length_add_one_eq; have := hcy.length_add_one_eq; omega)
  set S := Finset.univ.filter fun z : Perm (Fin n) ↦
    (PCS n).BruhatLE d z ∧ d ≠ z ∧ (PCS n).BruhatLE z y ∧ z ≠ y
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨by simp, hdc.bruhatLE, hdc.ne, hcy.bruhatLE, hcy.ne⟩
  obtain ⟨c', hc'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcS, hcard]; omega)
  obtain ⟨hc'ne, hc'S⟩ := Finset.mem_erase.mp hc'
  obtain ⟨_, hdc', hne1, hc'y, hne2⟩ := Finset.mem_filter.mp hc'S
  have := hdc'.length_lt_of_ne hne1; have := hc'y.length_lt_of_ne hne2
  have := hdc.length_add_one_eq; have := hcy.length_add_one_eq
  exact ⟨c', hc'ne, (PCS n).bruhatCovBy_iff.mpr ⟨hdc', by omega⟩,
    (PCS n).bruhatCovBy_iff.mpr ⟨hc'y, by omega⟩⟩

private theorem covBy_mul_inv_eq_swap {p q : Perm (Fin n)} (hpq : (PCS n).BruhatCovBy p q) :
    ∃ a b : Fin n, a ≠ b ∧ p * q⁻¹ = Equiv.swap a b :=
  let ⟨i, j, hij, _, hq⟩ := bruhatStep_iff_exists_swap_mul.mp hpq.bruhatStep
  ⟨i, j, hij.ne, by rw [hq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]; simp⟩

/-- **Coatom generation for symmetric-group Bruhat intervals**: for `x ≤ y`, `{c * y⁻¹ | x ≤ c ⋖ y}`
generates the same subgroup as all cover-edge transpositions `{p * q⁻¹ | x ≤ p ⋖ q ≤ y}`. -/
theorem closure_coatom_mul_inv_eq {x y : Perm (Fin n)} (hxy : (PCS n).BruhatLE x y) :
    Subgroup.closure {t : Perm (Fin n) | ∃ c : Perm (Fin n),
        (PCS n).BruhatLE x c ∧ (PCS n).BruhatCovBy c y ∧ t = c * y⁻¹} =
      Subgroup.closure {t : Perm (Fin n) | ∃ p q : Perm (Fin n),
        (PCS n).BruhatLE x p ∧ (PCS n).BruhatCovBy p q ∧ (PCS n).BruhatLE q y ∧ t = p * q⁻¹} := by
  let C (a b : Perm (Fin n)) := Subgroup.closure
    {t | ∃ c, (PCS n).BruhatLE a c ∧ (PCS n).BruhatCovBy c b ∧ t = c * b⁻¹}
  suffices H : ∀ d a b, (PCS n).BruhatLE a b → (PCS n).length b - (PCS n).length a = d →
      C a b = Subgroup.closure {t | ∃ p q, (PCS n).BruhatLE a p ∧ (PCS n).BruhatCovBy p q ∧
        (PCS n).BruhatLE q b ∧ t = p * q⁻¹} from H _ x y hxy rfl
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hab hd
    refine le_antisymm (Subgroup.closure_mono fun _ ⟨c, hac, hcb, ht⟩ ↦
      ⟨c, b, hac, hcb, (PCS n).bruhatLE_refl b, ht⟩) ?_
    rw [Subgroup.closure_le]; rintro _ ⟨p, q, hap, hpq, hqb, rfl⟩
    by_cases hq : q = b; · subst hq; exact Subgroup.subset_closure ⟨p, hap, hpq, rfl⟩
    obtain ⟨c, hqc, hcb⟩ := exists_coatom_of_bruhatLE_lt hqb hq
    have hac := hap.trans (hpq.bruhatLE.trans hqc)
    have := hcb.length_add_one_eq; have := hac.length_le
    have hmem_c : p * q⁻¹ ∈ C a c := by
      rw [ih ((PCS n).length c - (PCS n).length a) (by omega) a c hac rfl]
      exact Subgroup.subset_closure ⟨p, q, hap, hpq, hqc, rfl⟩
    suffices C a c ≤ C a b from this hmem_c
    rw [Subgroup.closure_le]; rintro _ ⟨r, har, hrc, rfl⟩
    obtain ⟨c', hc'ne, hrc', hc'b⟩ := exists_diamond_other_coatom hrc hcb
    obtain ⟨a₁, b₁, h1, ht1⟩ := covBy_mul_inv_eq_swap hrc
    obtain ⟨a₂, b₂, h2, ht2⟩ := covBy_mul_inv_eq_swap hcb
    obtain ⟨a₃, b₃, _, ht3⟩ := covBy_mul_inv_eq_swap hrc'
    obtain ⟨a₄, b₄, _, ht4⟩ := covBy_mul_inv_eq_swap hc'b
    have hmem24 := swap_mem_closure_of_swap_mul_eq_swap_mul h1 h2
      (a₃ := a₃) (b₃ := b₃) (a₄ := a₄) (b₄ := b₄)
      (by rw [← ht1, ← ht2, ← ht3, ← ht4]; group)
      (by rw [← ht2, ← ht4]; exact fun h ↦ hc'ne (mul_right_cancel h).symm)
    rw [← ht1, ← ht2, ← ht4] at hmem24
    suffices Subgroup.closure ({c * b⁻¹, c' * b⁻¹} : Set (Perm (Fin n))) ≤ C a b from this hmem24
    rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    exacts [Subgroup.subset_closure ⟨c, hac, hcb, rfl⟩,
      Subgroup.subset_closure ⟨c', har.trans hrc'.bruhatLE, hc'b, rfl⟩]

/-- Every `p ∈ [x, y]` satisfies `p * y⁻¹ ∈ ⟨c * y⁻¹ | x ≤ c ⋖ y⟩`. -/
theorem mul_inv_mem_closure_coatom {x y p : Perm (Fin n)}
    (hxp : (PCS n).BruhatLE x p) (hpy : (PCS n).BruhatLE p y) :
    p * y⁻¹ ∈ Subgroup.closure {t : Perm (Fin n) | ∃ c : Perm (Fin n),
      (PCS n).BruhatLE x c ∧ (PCS n).BruhatCovBy c y ∧ t = c * y⁻¹} := by
  rw [closure_coatom_mul_inv_eq (hxp.trans hpy)]
  induction hd : (PCS n).length y - (PCS n).length p generalizing p with
  | zero =>
    have : p = y := by by_contra hne; have := hpy.length_lt_of_ne hne; omega
    subst this; rw [mul_inv_cancel]; exact one_mem _
  | succ k ih =>
    obtain ⟨q, hpq, hqy⟩ := exists_atom_of_bruhatLE_lt hpy (fun h ↦ by subst h; simp at hd)
    have := hpq.length_add_one_eq; have := hqy.length_le
    rw [show p * y⁻¹ = (p * q⁻¹) * (q * y⁻¹) by group]
    exact mul_mem (Subgroup.subset_closure ⟨p, q, hxp, hpq, hqy, rfl⟩)
      (ih (hxp.trans hpq.bruhatLE) hqy (by omega))

/-- **Atom generation for symmetric-group Bruhat intervals**: for `x ≤ y`, `{x⁻¹ * a | x ⋖ a ≤ y}`
generates the same subgroup as all cover-edge transpositions `{p⁻¹ * q | x ≤ p ⋖ q ≤ y}`. -/
theorem closure_inv_mul_atom_eq {x y : Perm (Fin n)} (hxy : (PCS n).BruhatLE x y) :
    Subgroup.closure {t : Perm (Fin n) | ∃ a : Perm (Fin n),
        (PCS n).BruhatCovBy x a ∧ (PCS n).BruhatLE a y ∧ t = x⁻¹ * a} =
      Subgroup.closure {t : Perm (Fin n) | ∃ p q : Perm (Fin n),
        (PCS n).BruhatLE x p ∧ (PCS n).BruhatCovBy p q ∧ (PCS n).BruhatLE q y ∧ t = p⁻¹ * q} := by
  let φ (w : Perm (Fin n)) := w⁻¹ * Fin.revPerm; let ψ (w : Perm (Fin n)) := (w * Fin.revPerm)⁻¹
  have hφψ : ∀ w, φ (ψ w) = w := fun w ↦ by ext i; simp [φ, ψ]
  have hφ_le : ∀ a b, (PCS n).BruhatLE (φ b) (φ a) ↔ (PCS n).BruhatLE a b := fun a b ↦ by
    simp [φ, bruhatLE_mul_revPerm_iff, (PCS n).bruhatLE_inv_iff]
  have hφ_cov : ∀ a b, (PCS n).BruhatCovBy (φ b) (φ a) ↔ (PCS n).BruhatCovBy a b := fun a b ↦ by
    rw [bruhatCovBy_mul_revPerm_iff, (PCS n).bruhatCovBy_iff, (PCS n).bruhatCovBy_iff,
      (PCS n).bruhatLE_inv_iff, (PCS n).length_inv, (PCS n).length_inv]
  have hφ_mul : ∀ a b, (a⁻¹ * b)⁻¹ = φ b * (φ a)⁻¹ := fun a b ↦ by ext i; simp [φ]
  have hcl_inv : ∀ S : Set (Perm (Fin n)), Subgroup.closure ((·⁻¹) '' S) = Subgroup.closure S :=
    fun S ↦ le_antisymm
      (by rw [Subgroup.closure_le]; rintro _ ⟨_, hs, rfl⟩
          exact inv_mem (Subgroup.subset_closure hs))
      (by rw [Subgroup.closure_le]; intro _ hs
          simpa using inv_mem (Subgroup.subset_closure (Set.mem_image_of_mem (·⁻¹) hs)))
  have hrev := closure_coatom_mul_inv_eq ((hφ_le x y).mpr hxy)
  have hL : {t | ∃ c, (PCS n).BruhatLE (φ y) c ∧ (PCS n).BruhatCovBy c (φ x) ∧ t = c * (φ x)⁻¹} =
      (·⁻¹) '' {t | ∃ a, (PCS n).BruhatCovBy x a ∧ (PCS n).BruhatLE a y ∧ t = x⁻¹ * a} :=
    Set.ext fun _ ↦
      ⟨by rintro ⟨c, h1, h2, rfl⟩; rw [← hφψ c] at h1 h2 ⊢
          exact ⟨_, ⟨ψ c, (hφ_cov x _).mp h2, (hφ_le _ y).mp h1, rfl⟩, hφ_mul x _⟩,
       by rintro ⟨_, ⟨a, h1, h2, rfl⟩, rfl⟩
          exact ⟨φ a, (hφ_le a y).mpr h2, (hφ_cov x a).mpr h1, hφ_mul x a⟩⟩
  have hR : {t | ∃ p q, (PCS n).BruhatLE (φ y) p ∧ (PCS n).BruhatCovBy p q ∧
        (PCS n).BruhatLE q (φ x) ∧ t = p * q⁻¹} =
      (·⁻¹) '' {t | ∃ p q, (PCS n).BruhatLE x p ∧ (PCS n).BruhatCovBy p q ∧
        (PCS n).BruhatLE q y ∧ t = p⁻¹ * q} := Set.ext fun _ ↦
    ⟨by rintro ⟨p', q', h1, h2, h3, rfl⟩; rw [← hφψ p'] at h1 h2 ⊢; rw [← hφψ q'] at h2 h3 ⊢
        exact ⟨_, ⟨ψ q', ψ p', (hφ_le x _).mp h3, (hφ_cov _ _).mp h2, (hφ_le _ y).mp h1, rfl⟩,
          hφ_mul _ _⟩,
     by rintro ⟨_, ⟨p, q, h1, h2, h3, rfl⟩, rfl⟩
        exact ⟨φ q, φ p, (hφ_le q y).mpr h3, (hφ_cov p q).mpr h2, (hφ_le x p).mpr h1, hφ_mul p q⟩⟩
  rw [hL, hR, hcl_inv, hcl_inv] at hrev; exact hrev

/-- Every `p ∈ [x, y]` satisfies `x⁻¹ * p ∈ ⟨x⁻¹ * a | x ⋖ a ≤ y⟩`. -/
theorem inv_mul_mem_closure_atom {x y p : Perm (Fin n)}
    (hxp : (PCS n).BruhatLE x p) (hpy : (PCS n).BruhatLE p y) :
    x⁻¹ * p ∈ Subgroup.closure {t : Perm (Fin n) | ∃ a : Perm (Fin n),
      (PCS n).BruhatCovBy x a ∧ (PCS n).BruhatLE a y ∧ t = x⁻¹ * a} := by
  rw [closure_inv_mul_atom_eq (hxp.trans hpy)]
  induction hd : (PCS n).length p - (PCS n).length x generalizing p with
  | zero =>
    have : x = p := by by_contra hne; have := hxp.length_lt_of_ne hne; omega
    subst this; rw [inv_mul_cancel]; exact one_mem _
  | succ k ih =>
    obtain ⟨q, hxq, hqp⟩ := exists_coatom_of_bruhatLE_lt hxp (fun h ↦ by subst h; simp at hd)
    have := hqp.length_add_one_eq; have := hxq.length_le
    rw [show x⁻¹ * p = (x⁻¹ * q) * (q⁻¹ * p) by group]
    exact mul_mem (ih hxq (hqp.bruhatLE.trans hpy) (by omega))
      (Subgroup.subset_closure ⟨q, p, hxq, hqp, hpy, rfl⟩)

end CoatomAtomGeneration

/-! ### Section 2: Restricted Tableau Criterion and Swap-Decreasing Rank-Matrix Step -/

section RestrictedTableauAndSwapStep

variable {n : ℕ}

private theorem card_filter_le_iff_notMem {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) (P : Fin n → Fin n → Prop) [∀ i j, Decidable (P i j)] :
    (Finset.univ.filter fun i ↦ P i (u i)).card ≤ (Finset.univ.filter fun i ↦ P i (v i)).card ↔
      (Finset.univ.filter fun i ↦ i ∉ A ∧ P i (u i)).card ≤
        (Finset.univ.filter fun i ↦ i ∉ A ∧ P i (v i)).card := by
  have hsplit : ∀ w : Perm (Fin n), (Finset.univ.filter fun i ↦ P i (w i)).card =
      (Finset.univ.filter fun i ↦ i ∈ A ∧ P i (w i)).card +
      (Finset.univ.filter fun i ↦ i ∉ A ∧ P i (w i)).card := fun w ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
    congr 1; ext i; by_cases hi : i ∈ A <;> simp [hi]
  have hA : (Finset.univ.filter fun i ↦ i ∈ A ∧ P i (u i)) =
      (Finset.univ.filter fun i ↦ i ∈ A ∧ P i (v i)) :=
    Finset.filter_congr fun i _ ↦ by by_cases hi : i ∈ A <;> simp [hi, heq]
  rw [hsplit u, hsplit v, hA]; omega

/-- Upper rank-matrix comparison restricted to positions outside `A` where `u` and `v` agree. -/
theorem bruhatLE_iff_forall_rank_of_eqOn {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) :
    (PCS n).BruhatLE u v ↔ ∀ (k b : Fin n),
      (Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ k ∧ b ≤ u i).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ k ∧ b ≤ v i).card := by
  rw [bruhatLE_permCoxeterSystem_iff_rank_le]
  exact forall₂_congr fun k b ↦ card_filter_le_iff_notMem heq (fun i y ↦ i ≤ k ∧ b ≤ y)

/-- Lower rank-matrix comparison restricted to positions outside `A` where `u` and `v` agree. -/
theorem bruhatLE_iff_forall_rank_ge_of_eqOn {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) :
    (PCS n).BruhatLE u v ↔ ∀ (k b : Fin n),
      (Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ k ∧ v i ≤ b).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ k ∧ u i ≤ b).card := by
  rw [bruhatLE_permCoxeterSystem_iff_rank_ge]
  exact forall₂_congr fun k b ↦
    card_filter_le_iff_notMem (fun i hi ↦ (heq i hi).symm) (fun i y ↦ i ≤ k ∧ y ≤ b)

/-- Image under `w : Perm (Fin n)` of the first `k + 1` positions outside `A`. -/
def restrictedPrefixImage (A : Finset (Fin n)) (w : Perm (Fin n))
    (k : Fin (Aᶜ : Finset (Fin n)).card) : Finset (Fin n) :=
  ((Finset.Iic k).image (Aᶜ.orderEmbOfFin rfl)).image w

theorem restrictedPrefixImage_def (A : Finset (Fin n)) (w : Perm (Fin n))
    (k : Fin (Aᶜ : Finset (Fin n)).card) :
    restrictedPrefixImage A w k = ((Finset.Iic k).image (Aᶜ.orderEmbOfFin rfl)).image w := rfl

@[simp, grind =]
theorem mem_restrictedPrefixImage {A : Finset (Fin n)} {w : Perm (Fin n)}
    {k : Fin (Aᶜ : Finset (Fin n)).card} {x : Fin n} :
    x ∈ restrictedPrefixImage A w k ↔
      ∃ j : Fin (Aᶜ : Finset (Fin n)).card, j ≤ k ∧ w (Aᶜ.orderEmbOfFin rfl j) = x := by
  simp [restrictedPrefixImage_def]

@[simp]
theorem card_restrictedPrefixImage (A : Finset (Fin n)) (w : Perm (Fin n))
    (k : Fin (Aᶜ : Finset (Fin n)).card) : (restrictedPrefixImage A w k).card = k.val + 1 := by
  rw [restrictedPrefixImage_def, Finset.card_image_of_injective _ w.injective,
    Finset.card_image_of_injective _ (Aᶜ.orderEmbOfFin rfl).injective, Fin.card_Iic]

/-- **Restricted tableau order** relative to `A : Finset (Fin n)`. -/
def RestrictedTableauLE (A : Finset (Fin n)) (u v : Perm (Fin n)) : Prop :=
  ∀ k : Fin (Aᶜ : Finset (Fin n)).card,
    (restrictedPrefixImage A u k).GaleLe (restrictedPrefixImage A v k)

theorem restrictedTableauLE_def (A : Finset (Fin n)) (u v : Perm (Fin n)) :
    RestrictedTableauLE A u v ↔ ∀ k : Fin (Aᶜ : Finset (Fin n)).card,
      (restrictedPrefixImage A u k).GaleLe (restrictedPrefixImage A v k) := Iff.rfl

private theorem card_restrictedPrefixImage_filter (A : Finset (Fin n)) (w : Perm (Fin n))
    (k : Fin (Aᶜ : Finset (Fin n)).card) (p : Fin n → Prop) [DecidablePred p] :
    ((restrictedPrefixImage A w k).filter p).card =
      (Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ Aᶜ.orderEmbOfFin rfl k ∧ p (w i)).card := by
  have h : (restrictedPrefixImage A w k).filter p =
      (Finset.univ.filter fun i ↦ i ∉ A ∧ i ≤ Aᶜ.orderEmbOfFin rfl k ∧ p (w i)).image w := by
    ext y; simp only [Finset.mem_filter, mem_restrictedPrefixImage, Finset.mem_image,
      Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hjk, rfl⟩, hpy⟩
      exact ⟨Aᶜ.orderEmbOfFin rfl j, ⟨Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ rfl j),
        (Aᶜ.orderEmbOfFin rfl).monotone hjk, hpy⟩, rfl⟩
    · rintro ⟨i, ⟨hiA, hile, hpi⟩, rfl⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp
        (Finset.image_orderEmbOfFin_univ Aᶜ rfl ▸ Finset.mem_compl.mpr hiA)
      exact ⟨⟨j, (Aᶜ.orderEmbOfFin rfl).le_iff_le.mp hile, rfl⟩, hpi⟩
  rw [h, Finset.card_image_of_injective _ w.injective]

/-- **Restricted Tableau Criterion**: if `u, v` agree on `A`, then
`u ≤ v ↔ RestrictedTableauLE A u v`. -/
theorem bruhatLE_iff_restrictedTableauLE {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) : (PCS n).BruhatLE u v ↔ RestrictedTableauLE A u v := by
  rw [bruhatLE_iff_forall_rank_of_eqOn heq, restrictedTableauLE_def]
  refine ⟨fun h k ↦ (Finset.galeLe_iff_card_filter_ge _ _).mpr ⟨by simp, fun b ↦ ?_⟩,
    fun h a b ↦ ?_⟩
  · rw [card_restrictedPrefixImage_filter, card_restrictedPrefixImage_filter]
    exact h (Aᶜ.orderEmbOfFin rfl k) b
  · by_cases hex : ∃ i : Fin n, i ∉ A ∧ i ≤ a
    · set S := Finset.univ.filter fun i : Fin n ↦ i ∉ A ∧ i ≤ a
      have hSne : S.Nonempty := let ⟨i, h1, h2⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨by simp, h1, h2⟩⟩
      let m := S.max' hSne; have hmS := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp
        (Finset.image_orderEmbOfFin_univ Aᶜ rfl ▸ Finset.mem_compl.mpr hmS.2.1)
      have hf : ∀ w : Perm (Fin n), (Finset.univ.filter fun i ↦ i ∉ A ∧ i ≤ a ∧ b ≤ w i) =
          (Finset.univ.filter fun i ↦ i ∉ A ∧ i ≤ Aᶜ.orderEmbOfFin rfl k ∧ b ≤ w i) := fun w ↦ by
        rw [hk]; refine Finset.filter_congr fun i _ ↦ and_congr_right fun hiA ↦
          and_congr_left fun _ ↦ ⟨fun hia ↦ Finset.le_max' S i (Finset.mem_filter.mpr
            ⟨by simp, hiA, hia⟩), (·.trans hmS.2.2)⟩
      rw [hf u, hf v, ← card_restrictedPrefixImage_filter, ← card_restrictedPrefixImage_filter]
      exact ((Finset.galeLe_iff_card_filter_ge _ _).mp (h k)).2 b
    · have hf : ∀ w : Perm (Fin n), (Finset.univ.filter fun i ↦ i ∉ A ∧ i ≤ a ∧ b ≤ w i) = ∅ :=
        fun w ↦ Finset.filter_eq_empty_iff.mpr fun i _ ⟨h1, h2, _⟩ ↦ hex ⟨i, h1, h2⟩
      rw [hf u, hf v]

private def strictLowerRank (w : Perm (Fin n)) (k q : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ w j < q).card

private theorem bruhatLE_iff_forall_strictLowerRank {z v : Perm (Fin n)} :
    (PCS n).BruhatLE z v ↔ ∀ k q : Fin n, strictLowerRank v k q ≤ strictLowerRank z k q := by
  rw [bruhatLE_permCoxeterSystem_iff_rank_ge]
  have hshift : ∀ (w : Perm (Fin n)) (k a b : Fin n), a.val + 1 = b.val →
      (Finset.univ.filter fun j ↦ j ≤ k ∧ w j ≤ a) =
        (Finset.univ.filter fun j ↦ j ≤ k ∧ w j < b) := fun w k a b hab ↦
    Finset.filter_congr fun j _ ↦ by simp only [Fin.lt_def, Fin.le_def]; omega
  refine ⟨fun h k q ↦ ?_, fun h k b ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
    · have hf : ∀ w : Perm (Fin n), strictLowerRank w k q = 0 := fun w ↦
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨_, hlt⟩ ↦ by
          have : (w j).val < q.val := hlt; omega)
      simp [hf]
    · let q' : Fin n := ⟨q.val - 1, by omega⟩
      simpa only [strictLowerRank, ← hshift _ k q' q (by simp [q']; omega)] using h k q'
  · by_cases hb : b.val + 1 < n
    · let q : Fin n := ⟨b.val + 1, hb⟩
      rw [hshift v k b q rfl, hshift z k b q rfl]; exact h k q
    · have hf : ∀ w : Perm (Fin n), (Finset.univ.filter fun j ↦ j ≤ k ∧ w j ≤ b) =
          Finset.univ.filter fun j ↦ j ≤ k := fun w ↦
        Finset.filter_congr fun j _ ↦ by have := (w j).isLt; simp only [Fin.le_def]; omega
      rw [hf v, hf z]

private theorem strictLowerRank_mul_swap_eq (z : Perm (Fin n)) {m p : Fin n} (hmp : m < p)
    (hzmp : z m < z p) (k q : Fin n) :
    strictLowerRank (z * Equiv.swap m p) k q =
      if m ≤ k ∧ k < p ∧ z m < q ∧ q ≤ z p then strictLowerRank z k q - 1
      else strictLowerRank z k q := by
  by_cases hc : m ≤ k ∧ k < p ∧ z m < q ∧ q ≤ z p
  · obtain ⟨hmk, hkp, hzmq, hqzp⟩ := hc; rw [ite_eq_left ⟨hmk, hkp, hzmq, hqzp⟩]
    have hEq : (Finset.univ.filter fun j ↦ j ≤ k ∧ (z * Equiv.swap m p) j < q) =
        (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ z j < q).erase m := by
      ext j; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, mul_apply]
      by_cases hjm : j = m; · subst hjm; simp [hqzp.not_gt]
      by_cases hjp : j = p; · subst hjp; simp [hkp.not_ge]
      simp [hjm, Equiv.swap_apply_of_ne_of_ne hjm hjp]
    dsimp only [strictLowerRank]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨by simp, hmk, hzmq⟩)]
  · rw [ite_eq_right hc]
    by_cases hkm : k < m
    · refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun hjk ↦ ?_)
      simp [Equiv.swap_apply_of_ne_of_ne (hjk.trans_lt hkm).ne (hjk.trans_lt (hkm.trans hmp)).ne]
    push Not at hkm
    by_cases hpk : p ≤ k
    · have hsw_le : ∀ {j}, j ≤ k → Equiv.swap m p j ≤ k := fun hjk ↦ by
        rw [Equiv.swap_apply_def]; split_ifs; exacts [hpk, hmp.le.trans hpk, hjk]
      refine Finset.card_bij (fun j _ ↦ Equiv.swap m p j)
        (fun _ hj ↦ let ⟨_, hjk, hjq⟩ := Finset.mem_filter.mp hj
          Finset.mem_filter.mpr ⟨by simp, hsw_le hjk, hjq⟩)
        (fun _ _ _ _ h ↦ (Equiv.swap m p).injective h)
        (fun j hj ↦ let ⟨_, hjk, hjq⟩ := Finset.mem_filter.mp hj
          ⟨Equiv.swap m p j, Finset.mem_filter.mpr ⟨by simp, hsw_le hjk, by simpa using hjq⟩,
            Equiv.swap_apply_self m p j⟩)
    push Not at hpk
    have hq : q ≤ z m ∨ z p < q := by by_contra h'; push Not at h'; exact hc ⟨hkm, hpk, h'.1, h'.2⟩
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun hjk ↦ ?_)
    by_cases hjm : j = m
    · subst hjm; simp only [mul_apply, Equiv.swap_apply_left]
      rcases hq with h1 | h2
      exacts [by simp [h1.not_gt, (h1.trans hzmp.le).not_gt], by simp [h2, hzmp.trans h2]]
    simp [Equiv.swap_apply_of_ne_of_ne hjm (hjk.trans_lt hpk).ne]

private theorem card_band_eq_sub (w : Perm (Fin n)) (k q i : Fin n) (hqi : q ≤ i) :
    (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ q ≤ w j ∧ w j < i).card =
      strictLowerRank w k i - strictLowerRank w k q := by
  set A := Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ w j < q
  set B := Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ q ≤ w j ∧ w j < i
  have hadd : A.card + B.card = strictLowerRank w k i := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2.not_ge h2.2.1)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, _, h3⟩); exacts [⟨h1, lt_of_lt_of_le h2 hqi⟩, ⟨h1, h3⟩],
      fun ⟨h1, h2⟩ ↦ (lt_or_ge (w j) q).imp (⟨h1, ·⟩) (fun h ↦ ⟨h1, h, h2⟩)⟩
  change B.card = strictLowerRank w k i - A.card; omega

/-- **Swap-decreasing rank-matrix step**: if `z ≤ v` and
`|{k < p | v k < z p}| < |{k < p | z k < z p}|`, then there exists `m < p` with `z m < z p` such
that `z * Equiv.swap m p ≤ v`. -/
theorem exists_mul_swap_bruhatLE_of_rank_lt {z v : Perm (Fin n)} (hzv : (PCS n).BruhatLE z v)
    (p : Fin n) (hlt : (Finset.univ.filter fun k : Fin n ↦ k < p ∧ v k < z p).card <
      (Finset.univ.filter fun k : Fin n ↦ k < p ∧ z k < z p).card) :
    ∃ m : Fin n, m < p ∧ z m < z p ∧ (PCS n).BruhatLE (z * Equiv.swap m p) v := by
  obtain ⟨k_wit, hk_wit⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlt)
  obtain ⟨_, hk_lt, hzk_lt⟩ := Finset.mem_filter.mp hk_wit
  have hp_pos : 0 < p.val := Nat.zero_le k_wit.val |>.trans_lt hk_lt
  have hzp_pos : 0 < (z p).val := Nat.zero_le (z k_wit).val |>.trans_lt hzk_lt
  let p' : Fin n := ⟨p.val - 1, by omega⟩; let q₀ : Fin n := ⟨0, by omega⟩
  have hp'_gt : strictLowerRank v p' (z p) < strictLowerRank z p' (z p) := by
    have hf : ∀ w : Perm (Fin n), (Finset.univ.filter fun k ↦ k < p ∧ w k < z p) =
        (Finset.univ.filter fun k ↦ k ≤ p' ∧ w k < z p) := fun w ↦
      Finset.filter_congr fun k _ ↦ by simp only [Fin.lt_def, Fin.le_def, p']; omega
    simpa only [strictLowerRank, hf] using hlt
  have hle_all := bruhatLE_iff_forall_strictLowerRank.mp hzv
  have hmono : ∀ (w : Perm (Fin n)) (k : Fin n) {q₁ q₂ : Fin n}, q₁ ≤ q₂ →
      strictLowerRank w k q₁ ≤ strictLowerRank w k q₂ := fun w k _ _ hq ↦
    Finset.card_le_card fun _ hj ↦ let ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      Finset.mem_filter.mpr ⟨by simp, h1, lt_of_lt_of_le h2 hq⟩
  set EqSet := Finset.univ.filter fun k : Fin n ↦
    k < p ∧ strictLowerRank z k (z p) = strictLowerRank v k (z p)
  have hgt_all : ∀ k, (∀ k₀ ∈ EqSet, k₀ < k) → k < p →
      strictLowerRank v k (z p) < strictLowerRank z k (z p) := fun k hk hkp ↦
    lt_of_le_of_ne (hle_all k (z p)) fun heq ↦
      (hk k (Finset.mem_filter.mpr ⟨by simp, hkp, heq.symm⟩)).false
  have hex_m : ∀ k q, (∀ k₀ ∈ EqSet, k₀ < k) → k < p → q < z p →
      strictLowerRank z k q = strictLowerRank v k q →
      ∃ m, (∀ k₀ ∈ EqSet, k₀ < m) ∧ m ≤ k ∧ q ≤ z m ∧ z m < z p := by
    intro k q hab_k hkp hqzp hkq; by_cases hEq : EqSet.Nonempty
    · set k₀ := EqSet.max' hEq
      have hk₀ : k₀ < p ∧ strictLowerRank z k₀ (z p) = strictLowerRank v k₀ (z p) :=
        (Finset.mem_filter.mp (Finset.max'_mem EqSet hEq)).2
      have hk₀k : k₀ < k := hab_k k₀ (Finset.max'_mem EqSet hEq)
      set B₀ := Finset.univ.filter fun j : Fin n ↦ j ≤ k₀ ∧ q ≤ z j ∧ z j < z p
      set B₁ := Finset.univ.filter fun j : Fin n ↦ k₀ < j ∧ j ≤ k ∧ q ≤ z j ∧ z j < z p
      have hadd : B₀.card + B₁.card = strictLowerRank z k (z p) - strictLowerRank z k q := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1.not_gt h2.1),
          ← card_band_eq_sub z k q (z p) hqzp.le]
        congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro (⟨h1, h2, h3⟩ | ⟨_, h2, h3, h4⟩); exacts [⟨h1.trans hk₀k.le, h2, h3⟩,
          ⟨h2, h3, h4⟩], fun ⟨h1, h2, h3⟩ ↦ (le_or_gt j k₀).imp (⟨·, h2, h3⟩) (⟨·, h1, h2, h3⟩)⟩
      have hB₀ : B₀.card = strictLowerRank z k₀ (z p) - strictLowerRank z k₀ q :=
        card_band_eq_sub z k₀ q (z p) hqzp.le
      have hsub_v : strictLowerRank v k₀ (z p) - strictLowerRank v k₀ q ≤
          strictLowerRank v k (z p) - strictLowerRank v k q := by
        rw [← card_band_eq_sub v k₀ q (z p) hqzp.le, ← card_band_eq_sub v k q (z p) hqzp.le]
        exact Finset.card_le_card fun _ hj ↦ let ⟨_, ha, hb, hc⟩ := Finset.mem_filter.mp hj
          Finset.mem_filter.mpr ⟨by simp, ha.trans hk₀k.le, hb, hc⟩
      have := hgt_all k hab_k hkp; have := hle_all k₀ q; have := hk₀.2
      have := hmono z k₀ hqzp.le; have := hmono v k₀ hqzp.le
      have := hmono z k hqzp.le; have := hmono v k hqzp.le
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < B₁.card)
      obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hm
      exact ⟨m, fun k' hk' ↦ lt_of_le_of_lt (Finset.le_max' EqSet k' hk') h1, h2, h3, h4⟩
    · have := card_band_eq_sub z k q (z p) hqzp.le; have := hgt_all k hab_k hkp
      have := hmono z k hqzp.le; have := hmono v k hqzp.le
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin n ↦
        j ≤ k ∧ q ≤ z j ∧ z j < z p).card)
      obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hm
      exact ⟨m, fun k' hk' ↦ absurd ⟨k', hk'⟩ hEq, h1, h2, h3⟩
  suffices H : ∀ d k q, (∀ k₀ ∈ EqSet, k₀ < k) → k < p → q < z p → (z p).val - q.val = d →
      strictLowerRank z k q = strictLowerRank v k q →
      ∃ m, m < p ∧ z m < z p ∧ (PCS n).BruhatLE (z * Equiv.swap m p) v by
    have hab_p' : ∀ k₀ ∈ EqSet, k₀ < p' := fun k₀ hk₀ ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk₀
      have hne : k₀.val ≠ p.val - 1 := fun h ↦ by
        rw [show k₀ = p' from Fin.ext h] at h2; omega
      have : k₀.val < p.val := h1; exact Fin.lt_def.mpr (by dsimp [p']; omega)
    have h0 : ∀ w : Perm (Fin n), strictLowerRank w p' q₀ = 0 := fun w ↦ Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ ⟨_, h⟩ ↦ by have : (w j).val < 0 := h; omega)
    exact H _ p' q₀ hab_p' (by simp [Fin.lt_def, p']; omega) (by simp [Fin.lt_def, q₀]; omega) rfl
      (by rw [h0 z, h0 v])
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k q hab_k hkp hqzp hd hkq_eq
    obtain ⟨m, hab_m, hmk, hqzm, hzmzp⟩ := hex_m k q hab_k hkp hqzp hkq_eq
    have hmp : m < p := lt_of_le_of_lt hmk hkp
    by_cases hok : ∀ k' q', m ≤ k' → k' < p → z m < q' → q' ≤ z p →
        strictLowerRank v k' q' < strictLowerRank z k' q'
    · refine ⟨m, hmp, hzmzp, bruhatLE_iff_forall_strictLowerRank.mpr fun k' q' ↦ ?_⟩
      rw [strictLowerRank_mul_swap_eq z hmp hzmzp k' q']; split_ifs with hc
      · have := hok k' q' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2; omega
      · exact hle_all k' q'
    · push Not at hok; obtain ⟨k', q', hmk', hk'p, hzmq', hq'le, hge⟩ := hok
      have heq' := le_antisymm hge (hle_all k' q')
      have hab_k' : ∀ k₀ ∈ EqSet, k₀ < k' := fun k₀ hk₀ ↦ lt_of_lt_of_le (hab_m k₀ hk₀) hmk'
      have hq'lt : q' < z p := lt_of_le_of_ne hq'le fun hEq ↦ by
        rw [hEq] at heq'; have := hgt_all k' hab_k' hk'p; omega
      have : q.val < q'.val := lt_of_le_of_lt hqzm hzmq'; have : q'.val < (z p).val := hq'lt
      exact ih ((z p).val - q'.val) (by omega) k' q' hab_k' hk'p hq'lt rfl heq'

end RestrictedTableauAndSwapStep

/-! ### Section 3: Fixed Positions, `A`-Reduction, and Bruhat Interval Reduction -/

section BruhatIntervalReduction

variable {n : ℕ}

/-- Fixed positions $\mathrm{Fix}([u, v])$: positions where every $x \in [u, v]$ equals `u i`. -/
def bruhatIntervalFix (u v : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ∀ x : Perm (Fin n),
    (PCS n).BruhatLE u x → (PCS n).BruhatLE x v → x i = u i

theorem bruhatIntervalFix_def (u v : Perm (Fin n)) :
    bruhatIntervalFix u v = Finset.univ.filter fun i : Fin n ↦ ∀ x : Perm (Fin n),
      (PCS n).BruhatLE u x → (PCS n).BruhatLE x v → x i = u i := rfl

@[simp, grind =]
theorem mem_bruhatIntervalFix_iff {u v : Perm (Fin n)} {i : Fin n} :
    i ∈ bruhatIntervalFix u v ↔ ∀ x : Perm (Fin n),
      (PCS n).BruhatLE u x → (PCS n).BruhatLE x v → x i = u i := by simp [bruhatIntervalFix_def]

/-- For `u ≤ v`, `i ∈ bruhatIntervalFix u v` iff every `x, y ∈ [u, v]` satisfy `x i = y i`. -/
theorem mem_bruhatIntervalFix_iff_forall_eq {u v : Perm (Fin n)} (huv : (PCS n).BruhatLE u v)
    {i : Fin n} :
    i ∈ bruhatIntervalFix u v ↔ ∀ x y : Perm (Fin n),
      (PCS n).BruhatLE u x → (PCS n).BruhatLE x v →
      (PCS n).BruhatLE u y → (PCS n).BruhatLE y v → x i = y i := by
  rw [mem_bruhatIntervalFix_iff]
  exact ⟨fun h x y hux hxv huy hyv ↦ (h x hux hxv).trans (h y huy hyv).symm,
    fun h x hux hxv ↦ h x u hux hxv ((PCS n).bruhatLE_refl u) huv⟩

/-- A Bruhat interval $[u, v]$ is **reduced** if $\mathrm{Fix}([u, v]) = \emptyset$. -/
def isReducedBruhatInterval (u v : Perm (Fin n)) : Prop := bruhatIntervalFix u v = ∅

@[simp, grind =]
theorem isReducedBruhatInterval_iff {u v : Perm (Fin n)} :
    isReducedBruhatInterval u v ↔ bruhatIntervalFix u v = ∅ := Iff.rfl

private theorem closure_fix_apply {S : Set (Perm (Fin n))} {x : Fin n}
    (hS : ∀ g ∈ S, g x = x) {g : Perm (Fin n)} (hg : g ∈ Subgroup.closure S) : g x = x :=
  Subgroup.closure_induction (p := fun g _ ↦ g x = x) hS rfl
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun a _ ha ↦ by simpa using (congrArg (a⁻¹ : Perm (Fin n)) ha).symm) hg

/-- **Atom characterization of non-fixed positions**. -/
theorem notMem_bruhatIntervalFix_iff_exists_atom {u v : Perm (Fin n)} {i : Fin n} :
    i ∉ bruhatIntervalFix u v ↔ ∃ a : Perm (Fin n),
      (PCS n).BruhatCovBy u a ∧ (PCS n).BruhatLE a v ∧ a i ≠ u i := by
  refine ⟨fun hi ↦ ?_, fun ⟨a, hua, hav, hne⟩ hi ↦
    hne (mem_bruhatIntervalFix_iff.mp hi a hua.bruhatLE hav)⟩
  by_contra hno; push Not at hno; apply hi; rw [mem_bruhatIntervalFix_iff]; intro x hux hxv
  simpa [mul_apply] using congrArg u (closure_fix_apply (x := i)
    (by rintro _ ⟨a, hua, hav, rfl⟩; simp [hno a hua hav]) (inv_mul_mem_closure_atom hux hxv))

/-- **Coatom characterization of non-fixed positions** (for `u ≤ v`). -/
theorem notMem_bruhatIntervalFix_iff_exists_coatom {u v : Perm (Fin n)}
    (huv : (PCS n).BruhatLE u v) {i : Fin n} :
    i ∉ bruhatIntervalFix u v ↔ ∃ c : Perm (Fin n),
      (PCS n).BruhatLE u c ∧ (PCS n).BruhatCovBy c v ∧ c i ≠ v i := by
  refine ⟨fun hi ↦ ?_, fun ⟨c, huc, hcv, hne⟩ hi ↦
    hne ((mem_bruhatIntervalFix_iff.mp hi c huc hcv.bruhatLE).trans
      (mem_bruhatIntervalFix_iff.mp hi v huv ((PCS n).bruhatLE_refl v)).symm)⟩
  by_contra hno; push Not at hno; apply hi; rw [mem_bruhatIntervalFix_iff_forall_eq huv]
  have hxv : ∀ x, (PCS n).BruhatLE u x → (PCS n).BruhatLE x v → x i = v i := fun x hux hxv ↦ by
    simpa [mul_apply] using closure_fix_apply (x := v i)
      (by rintro _ ⟨c, huc, hcv, rfl⟩; simp [hno c huc hcv]) (mul_inv_mem_closure_coatom hux hxv)
  exact fun x y h1 h2 h3 h4 ↦ (hxv x h1 h2).trans (hxv y h3 h4).symm

/-- Order-preserving enumeration `Fin (n - A.card) ≃o ↥(Aᶜ : Finset (Fin n))`. -/
def complOrderIso (A : Finset (Fin n)) : Fin (n - A.card) ≃o ↥(Aᶜ : Finset (Fin n)) :=
  (Aᶜ : Finset (Fin n)).orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])

/-- Order-preserving enumeration `Fin (n - A.card) ≃o ↥((A.image w)ᶜ : Finset (Fin n))`. -/
def imageComplOrderIso (A : Finset (Fin n)) (w : Perm (Fin n)) :
    Fin (n - A.card) ≃o ↥((A.image w)ᶜ : Finset (Fin n)) :=
  ((A.image w)ᶜ : Finset (Fin n)).orderIsoOfFin
    (by rw [Finset.card_compl, Finset.card_image_of_injective _ w.injective, Fintype.card_fin])

/-- Bijection `↥(Aᶜ) ≃ ↥((A.image w)ᶜ)` induced by restricting `w : Perm (Fin n)`. -/
def restrictComplEquiv (A : Finset (Fin n)) (w : Perm (Fin n)) :
    ↥(Aᶜ : Finset (Fin n)) ≃ ↥((A.image w)ᶜ : Finset (Fin n)) where
  toFun x := ⟨w x.1, Finset.mem_compl.mpr fun h ↦ let ⟨a, ha, haw⟩ := Finset.mem_image.mp h
    (Finset.mem_compl.mp x.2) (w.injective haw ▸ ha)⟩
  invFun y := ⟨w⁻¹ y.1, Finset.mem_compl.mpr fun h ↦
    (Finset.mem_compl.mp y.2) (Finset.mem_image.mpr ⟨w⁻¹ y.1, h, by simp⟩)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- The **`A`-reduction** $\mathrm{Red}_A(w) \in \mathfrak{S}_{n - |A|}$ obtained by deleting
positions `A` and rescaling remaining positions and values to `Fin (n - A.card)`. -/
def reducePerm (A : Finset (Fin n)) (w : Perm (Fin n)) : Perm (Fin (n - A.card)) :=
  (complOrderIso A).toEquiv.trans
    ((restrictComplEquiv A w).trans (imageComplOrderIso A w).symm.toEquiv)

theorem reducePerm_def (A : Finset (Fin n)) (w : Perm (Fin n)) :
    reducePerm A w = (complOrderIso A).toEquiv.trans
      ((restrictComplEquiv A w).trans (imageComplOrderIso A w).symm.toEquiv) := rfl

@[simp, grind =]
theorem val_imageComplOrderIso_reducePerm (A : Finset (Fin n)) (w : Perm (Fin n))
    (i : Fin (n - A.card)) :
    ((imageComplOrderIso A w) (reducePerm A w i) : Fin n) = w (complOrderIso A i) := by
  simp [reducePerm_def, restrictComplEquiv]

private theorem orderEmbOfFin_congr {m : ℕ} {s t : Finset (Fin n)} (h : s = t)
    (hs : s.card = m) (ht : t.card = m) (k : Fin m) :
    s.orderEmbOfFin hs k = t.orderEmbOfFin ht k := by subst h; rfl

private theorem imageComplOrderIso_congr {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) (k : Fin (n - A.card)) :
    (imageComplOrderIso A u k : Fin n) = (imageComplOrderIso A v k : Fin n) := by
  simp only [imageComplOrderIso, Finset.coe_orderIsoOfFin_apply]
  exact orderEmbOfFin_congr (by rw [Finset.image_congr fun a ha ↦ heq a ha]) _ _ k

@[simp]
theorem reducePerm_one (A : Finset (Fin n)) : reducePerm A (1 : Perm (Fin n)) = 1 := by
  ext k
  have h2 : (imageComplOrderIso A (1 : Perm (Fin n)) k : Fin n) = (complOrderIso A k : Fin n) := by
    simp only [imageComplOrderIso, complOrderIso, Finset.coe_orderIsoOfFin_apply]
    exact orderEmbOfFin_congr (by simp) _ _ k
  exact congrArg Fin.val ((imageComplOrderIso A 1).injective
    (Subtype.ext ((val_imageComplOrderIso_reducePerm A 1 k).trans (by simpa using h2.symm))))

/-- Monotonicity comparison of `reducePerm A w` values against `w` values on `Aᶜ`. -/
theorem reducePerm_le_iff {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) (i j : Fin (n - A.card)) :
    reducePerm A u i ≤ reducePerm A v j ↔ u (complOrderIso A i) ≤ v (complOrderIso A j) := by
  rw [← (imageComplOrderIso A u).le_iff_le, Subtype.mk_le_mk,
    imageComplOrderIso_congr heq (reducePerm A v j),
    val_imageComplOrderIso_reducePerm, val_imageComplOrderIso_reducePerm]

/-- **`reducePerm` preserves and reflects strong Bruhat order** on pairs agreeing on `A`. -/
theorem reducePerm_bruhatLE_iff {A : Finset (Fin n)} {u v : Perm (Fin n)}
    (heq : ∀ i ∈ A, u i = v i) :
    (PCS (n - A.card)).BruhatLE (reducePerm A u) (reducePerm A v) ↔ (PCS n).BruhatLE u v := by
  have hcard : (Aᶜ : Finset (Fin n)).card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hf : StrictMono (fun k ↦ (imageComplOrderIso A u k : Fin n)) :=
    fun _ _ h ↦ (imageComplOrderIso A u).strictMono h
  rw [bruhatLE_permCoxeterSystem_iff_wordTableauLe,
    ← Function.wordTableauLe_comp_strictMono_iff hf, bruhatLE_iff_restrictedTableauLE heq]
  have hpref : ∀ (w : Perm (Fin n)) (k : Fin (Aᶜ : Finset (Fin n)).card), (∀ i ∈ A, u i = w i) →
      Function.prefixImage ((fun k ↦ (imageComplOrderIso A u k : Fin n)) ∘ reducePerm A w)
        (k.val + 1) = restrictedPrefixImage A w k := fun w k hw ↦ by
    ext x; simp only [Function.mem_prefixImage, Function.comp_apply, mem_restrictedPrefixImage]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨⟨i.val, by omega⟩, Nat.le_of_lt_succ hi, ?_⟩
      rw [imageComplOrderIso_congr hw, val_imageComplOrderIso_reducePerm]
      exact congrArg w ((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := rfl)
        (h' := hcard)).mpr rfl)
    · rintro ⟨j, hj, rfl⟩; refine ⟨⟨j.val, by omega⟩, Nat.lt_succ_of_le hj, ?_⟩
      rw [imageComplOrderIso_congr hw, val_imageComplOrderIso_reducePerm]
      exact congrArg w ((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hcard)
        (h' := rfl)).mpr rfl)
  refine ⟨fun h k ↦ by
      simpa only [hpref u k (fun _ _ ↦ rfl), hpref v k heq] using h (k.val + 1) (by omega),
    fun h j hj ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa only [Function.prefixImage_zero] using Finset.GaleLe.refl _
  · let k : Fin (Aᶜ : Finset (Fin n)).card := ⟨j - 1, by omega⟩
    rw [show j = k.val + 1 by simp [k]; omega, hpref u k (fun _ _ ↦ rfl), hpref v k heq]
    exact h k

/-- `reducePerm A` is injective on the fiber of permutations agreeing with `u` on `A`. -/
theorem reducePerm_injective_of_eqOn {A : Finset (Fin n)} {u x y : Perm (Fin n)}
    (hx : ∀ i ∈ A, x i = u i) (hy : ∀ i ∈ A, y i = u i)
    (hred : reducePerm A x = reducePerm A y) : x = y := by
  have heq : ∀ i ∈ A, x i = y i := fun i hi ↦ (hx i hi).trans (hy i hi).symm
  exact ((reducePerm_bruhatLE_iff heq).mp (hred ▸ (PCS _).bruhatLE_refl _)).antisymm
    ((reducePerm_bruhatLE_iff fun i hi ↦ (heq i hi).symm).mp (hred ▸ (PCS _).bruhatLE_refl _))

/-- Inverse for `reducePerm A`: unique permutation agreeing with `u` on `A` reducing to `σ`. -/
noncomputable def expandPerm (A : Finset (Fin n)) (u : Perm (Fin n))
    (σ : Perm (Fin (n - A.card))) : Perm (Fin n) := by
  let f : Fin n → Fin n := fun i ↦ if hi : i ∈ A then u i
    else (imageComplOrderIso A u (σ ((complOrderIso A).symm ⟨i, Finset.mem_compl.mpr hi⟩)) : Fin n)
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij ↦ ?_)
  dsimp only [f] at hij; by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · rw [dite_eq_left hi, dite_eq_left hj] at hij; exact u.injective hij
  · rw [dite_eq_left hi, dite_eq_right hj] at hij
    exact absurd (hij ▸ Finset.mem_image_of_mem u hi)
      (Finset.mem_compl.mp (imageComplOrderIso A u _).2)
  · rw [dite_eq_right hi, dite_eq_left hj] at hij
    exact absurd (hij.symm ▸ Finset.mem_image_of_mem u hj)
      (Finset.mem_compl.mp (imageComplOrderIso A u _).2)
  · rw [dite_eq_right hi, dite_eq_right hj] at hij
    exact congrArg Subtype.val ((complOrderIso A).symm.injective
      (σ.injective ((imageComplOrderIso A u).injective (Subtype.ext hij))))

theorem expandPerm_apply_of_mem {A : Finset (Fin n)} {u : Perm (Fin n)}
    (σ : Perm (Fin (n - A.card))) {i : Fin n} (hi : i ∈ A) :
    expandPerm A u σ i = u i := by simp [expandPerm, hi]

theorem expandPerm_apply_of_notMem {A : Finset (Fin n)} {u : Perm (Fin n)}
    (σ : Perm (Fin (n - A.card))) {i : Fin n} (hi : i ∉ A) :
    expandPerm A u σ i =
      (imageComplOrderIso A u (σ ((complOrderIso A).symm ⟨i, Finset.mem_compl.mpr hi⟩)) : Fin n) :=
  by simp [expandPerm, hi]

@[simp]
theorem reducePerm_expandPerm (A : Finset (Fin n)) (u : Perm (Fin n))
    (σ : Perm (Fin (n - A.card))) : reducePerm A (expandPerm A u σ) = σ := by
  have heq : ∀ i ∈ A, u i = expandPerm A u σ i := fun i hi ↦ (expandPerm_apply_of_mem σ hi).symm
  ext k; have h1 := val_imageComplOrderIso_reducePerm A (expandPerm A u σ) k
  rw [expandPerm_apply_of_notMem σ (Finset.mem_compl.mp (complOrderIso A k).2),
    show (complOrderIso A).symm ⟨(complOrderIso A k : Fin n),
      Finset.mem_compl.mpr (Finset.mem_compl.mp (complOrderIso A k).2)⟩ = k from
      (complOrderIso A).symm_apply_apply k] at h1
  exact congrArg Fin.val ((imageComplOrderIso A u).injective
    (Subtype.ext ((imageComplOrderIso_congr heq _).trans h1)))

@[simp]
theorem expandPerm_reducePerm {A : Finset (Fin n)} {u w : Perm (Fin n)}
    (hw : ∀ i ∈ A, w i = u i) : expandPerm A u (reducePerm A w) = w :=
  reducePerm_injective_of_eqOn (fun _ hi ↦ expandPerm_apply_of_mem _ hi) hw
    (reducePerm_expandPerm A u (reducePerm A w))

/-- Surjectivity of `reducePerm A` from the fiber of permutations agreeing with `u` on `A`. -/
theorem exists_reducePerm_eq_of_eqOn (A : Finset (Fin n)) (u : Perm (Fin n))
    (σ : Perm (Fin (n - A.card))) :
    ∃ w : Perm (Fin n), (∀ i ∈ A, w i = u i) ∧ reducePerm A w = σ :=
  ⟨expandPerm A u σ, fun _ hi ↦ expandPerm_apply_of_mem σ hi, reducePerm_expandPerm A u σ⟩

/-- `reducePerm (bruhatIntervalFix u v)` preserves and reflects Bruhat order on `[u, v]`. -/
theorem reducePerm_bruhatLE_iff_of_mem {u v x y : Perm (Fin n)}
    (hux : (PCS n).BruhatLE u x) (hxv : (PCS n).BruhatLE x v)
    (huy : (PCS n).BruhatLE u y) (hyv : (PCS n).BruhatLE y v) :
    (PCS (n - (bruhatIntervalFix u v).card)).BruhatLE
        (reducePerm (bruhatIntervalFix u v) x) (reducePerm (bruhatIntervalFix u v) y) ↔
      (PCS n).BruhatLE x y :=
  reducePerm_bruhatLE_iff fun _ hi ↦
    (mem_bruhatIntervalFix_iff.mp hi x hux hxv).trans
      (mem_bruhatIntervalFix_iff.mp hi y huy hyv).symm

/-- **Order isomorphism of Bruhat interval reduction**: for `u ≤ v` and `A = bruhatIntervalFix u v`,
`reducePerm A` gives `Set.Icc u v ≃o Set.Icc (reducePerm A u) (reducePerm A v)`. -/
noncomputable def reduceBruhatIntervalOrderIso {u v : Perm (Fin n)} (huv : (PCS n).BruhatLE u v) :
    let _ : PartialOrder (Perm (Fin n)) := (PCS n).bruhatPartialOrder
    let _ : PartialOrder (Perm (Fin (n - (bruhatIntervalFix u v).card))) :=
      (PCS (n - (bruhatIntervalFix u v).card)).bruhatPartialOrder
    Set.Icc u v ≃o
      Set.Icc (reducePerm (bruhatIntervalFix u v) u) (reducePerm (bruhatIntervalFix u v) v) := by
  let _ : PartialOrder (Perm (Fin n)) := (PCS n).bruhatPartialOrder
  let _ : PartialOrder (Perm (Fin (n - (bruhatIntervalFix u v).card))) :=
    (PCS (n - (bruhatIntervalFix u v).card)).bruhatPartialOrder
  have hle : ∀ {m : ℕ} (a b : Perm (Fin m)),
      @LE.le _ (PCS m).bruhatPartialOrder.toLE a b ↔ (PCS m).BruhatLE a b := fun a b ↦
    iff_of_eq (congrFun (congrFun (PCS _).bruhatPartialOrder_le a) b)
  have hv_eq : ∀ i ∈ bruhatIntervalFix u v, v i = u i := fun _ hi ↦
    mem_bruhatIntervalFix_iff.mp hi v huv ((PCS n).bruhatLE_refl v)
  have hmem : ∀ x : Set.Icc u v, (PCS n).BruhatLE u x.1 ∧ (PCS n).BruhatLE x.1 v := fun x ↦
    ⟨(hle _ _).mp x.2.1, (hle _ _).mp x.2.2⟩
  exact
    { toFun := fun x ↦ ⟨reducePerm (bruhatIntervalFix u v) x.1,
        ⟨(hle _ _).mpr ((reducePerm_bruhatLE_iff_of_mem ((PCS n).bruhatLE_refl u) huv
            (hmem x).1 (hmem x).2).mpr (hmem x).1),
         (hle _ _).mpr ((reducePerm_bruhatLE_iff_of_mem (hmem x).1 (hmem x).2 huv
            ((PCS n).bruhatLE_refl v)).mpr (hmem x).2)⟩⟩
      invFun := fun y ↦ ⟨expandPerm (bruhatIntervalFix u v) u y.1,
        ⟨(hle _ _).mpr ((reducePerm_bruhatLE_iff fun _ hi ↦ (expandPerm_apply_of_mem _ hi).symm).mp
            (by simpa [reducePerm_expandPerm] using (hle _ _).mp y.2.1)),
         (hle _ _).mpr ((reducePerm_bruhatLE_iff fun i hi ↦
            (expandPerm_apply_of_mem _ hi).trans (hv_eq i hi).symm).mp
            (by simpa [reducePerm_expandPerm] using (hle _ _).mp y.2.2))⟩⟩
      left_inv := fun x ↦ Subtype.ext (expandPerm_reducePerm fun _ hi ↦
        mem_bruhatIntervalFix_iff.mp hi x.1 (hmem x).1 (hmem x).2)
      right_inv := fun y ↦ Subtype.ext (reducePerm_expandPerm _ u y.1)
      map_rel_iff' := fun {x₁ x₂} ↦ (hle _ _).trans
        ((reducePerm_bruhatLE_iff_of_mem (hmem x₁).1 (hmem x₁).2 (hmem x₂).1 (hmem x₂).2).trans
          (hle _ _).symm) }

/-- The reduced interval `[reducePerm A u, reducePerm A v]` is itself reduced. -/
theorem isReducedBruhatInterval_reducePerm {u v : Perm (Fin n)} (huv : (PCS n).BruhatLE u v) :
    isReducedBruhatInterval
      (reducePerm (bruhatIntervalFix u v) u) (reducePerm (bruhatIntervalFix u v) v) := by
  set A := bruhatIntervalFix u v
  rw [isReducedBruhatInterval_iff, Finset.eq_empty_iff_forall_notMem]
  intro k hk; apply Finset.mem_compl.mp (complOrderIso A k).2; rw [mem_bruhatIntervalFix_iff]
  intro x hux hxv
  have hkx := mem_bruhatIntervalFix_iff.mp hk (reducePerm A x)
    ((reducePerm_bruhatLE_iff_of_mem ((PCS n).bruhatLE_refl u) huv hux hxv).mpr hux)
    ((reducePerm_bruhatLE_iff_of_mem hux hxv huv ((PCS n).bruhatLE_refl v)).mpr hxv)
  rw [← val_imageComplOrderIso_reducePerm A x k, hkx,
    imageComplOrderIso_congr (fun _ hi ↦ mem_bruhatIntervalFix_iff.mp hi x hux hxv) _,
    val_imageComplOrderIso_reducePerm]

/-- Reduction preserves Bruhat covering relations inside `[u, v]`. -/
theorem bruhatCovBy_reducePerm {u v p q : Perm (Fin n)} (hup : (PCS n).BruhatLE u p)
    (hpq : (PCS n).BruhatCovBy p q) (hqv : (PCS n).BruhatLE q v) :
    (PCS (n - (bruhatIntervalFix u v).card)).BruhatCovBy
      (reducePerm (bruhatIntervalFix u v) p) (reducePerm (bruhatIntervalFix u v) q) := by
  set A := bruhatIntervalFix u v
  have hp_eq : ∀ i ∈ A, p i = u i := fun _ hi ↦
    mem_bruhatIntervalFix_iff.mp hi p hup (hpq.bruhatLE.trans hqv)
  have hq_eq : ∀ i ∈ A, q i = u i := fun _ hi ↦
    mem_bruhatIntervalFix_iff.mp hi q (hup.trans hpq.bruhatLE) hqv
  have hle_img : (PCS (n - A.card)).BruhatLE (reducePerm A p) (reducePerm A q) :=
    (reducePerm_bruhatLE_iff_of_mem hup (hpq.bruhatLE.trans hqv) (hup.trans hpq.bruhatLE) hqv).mpr
      hpq.bruhatLE
  rw [(PCS (n - A.card)).bruhatCovBy_iff]; refine ⟨hle_img, ?_⟩
  obtain ⟨w, hpw, hwq, hlen⟩ := hle_img.exists_bruhatStep_of_ne
    (fun hEq ↦ hpq.ne (reducePerm_injective_of_eqOn hp_eq hq_eq hEq))
  have hp_ew := (reducePerm_bruhatLE_iff fun i hi ↦
    (hp_eq i hi).trans (expandPerm_apply_of_mem w hi).symm).mp
      (by simpa [reducePerm_expandPerm] using hpw)
  have hew_q := (reducePerm_bruhatLE_iff fun i hi ↦
    (expandPerm_apply_of_mem w hi).trans (hq_eq i hi).symm).mp
      (by simpa [reducePerm_expandPerm] using hwq.bruhatLE)
  have hp_eq_ew : p = expandPerm A u w := by
    by_contra hne; have := hp_ew.length_lt_of_ne hne; have := hpq.length_add_one_eq
    have := hew_q.length_lt_of_ne fun hEq ↦ hwq.length_lt.ne
      (congrArg (PCS (n - A.card)).length
        (by simpa [reducePerm_expandPerm] using congrArg (reducePerm A) hEq))
    omega
  rwa [hp_eq_ew, reducePerm_expandPerm]

/-- Reduction preserves Coxeter length differences within `[u, v]`. -/
theorem length_sub_reducePerm_eq {u v x y : Perm (Fin n)} (hux : (PCS n).BruhatLE u x)
    (hxy : (PCS n).BruhatLE x y) (hyv : (PCS n).BruhatLE y v) :
    (PCS (n - (bruhatIntervalFix u v).card)).length (reducePerm (bruhatIntervalFix u v) y) -
      (PCS (n - (bruhatIntervalFix u v).card)).length (reducePerm (bruhatIntervalFix u v) x) =
      (PCS n).length y - (PCS n).length x := by
  induction hd : (PCS n).length y - (PCS n).length x generalizing y with
  | zero =>
    have : x = y := by by_contra hne; have := hxy.length_lt_of_ne hne; omega
    subst this; simp
  | succ k ih =>
    obtain ⟨c, hxc, hcy⟩ := exists_coatom_of_bruhatLE_lt hxy (fun h ↦ by subst h; simp at hd)
    have := hcy.length_add_one_eq; have := hxc.length_le
    have := ih hxc (hcy.bruhatLE.trans hyv) (by omega)
    have := (bruhatCovBy_reducePerm (hux.trans hxc) hcy hyv).length_add_one_eq
    have := ((reducePerm_bruhatLE_iff_of_mem hux (hxy.trans hyv) (hux.trans hxc)
      (hcy.bruhatLE.trans hyv)).mpr hxc).length_le
    omega

end BruhatIntervalReduction

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Positive witness on `Fin 3`: `[1, Fin.revPerm]` is reduced. -/
theorem isReducedBruhatInterval_finThree_witness :
    isReducedBruhatInterval (1 : Perm (Fin 3)) Fin.revPerm := by
  rw [isReducedBruhatInterval_iff, Finset.eq_empty_iff_forall_notMem]; intro i hi
  have hrev := mem_bruhatIntervalFix_iff.mp hi Fin.revPerm
    ((PCS 3).one_bruhatLE _) ((PCS 3).bruhatLE_refl _)
  have hs0 := mem_bruhatIntervalFix_iff.mp hi (Equiv.swap (0 : Fin 3) 1)
    ((PCS 3).one_bruhatLE _) (bruhatLE_revPerm _)
  fin_cases i
  exacts [absurd hrev (by decide), absurd hs0 (by decide), absurd hrev (by decide)]

/-- Negative witness on `Fin 4`: `[1, Equiv.swap 0 1]` is not reduced (position `2` is fixed). -/
theorem not_isReducedBruhatInterval_finFour_witness :
    ¬ isReducedBruhatInterval (1 : Perm (Fin 4)) (Equiv.swap (0 : Fin 4) 1) := fun hred ↦ by
  have h2 : (2 : Fin 4) ∈ bruhatIntervalFix (1 : Perm (Fin 4)) (Equiv.swap (0 : Fin 4) 1) := by
    rw [mem_bruhatIntervalFix_iff]; intro x _ hxv
    have hlen : (PCS 4).length (Equiv.swap (0 : Fin 4) 1) = 1 := by
      have h := length_mul_swap_eq (1 : Perm (Fin 4)) (a := 0) (b := 1) (by decide) (by decide)
      have hemp : rightBetweennessSet (1 : Perm (Fin 4)) 0 1 = ∅ := by
        ext k; simp only [mem_rightBetweennessSet, Finset.notMem_empty, iff_false]
        fin_cases k <;> decide
      simpa [(PCS 4).length_one, hemp] using h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hxv.length_le.trans hlen.le) with h0 | h1
    · rw [(PCS 4).length_eq_zero_iff.mp h0]
    · rw [show x = Equiv.swap (0 : Fin 4) 1 by
        by_contra hne; have := hxv.length_lt_of_ne hne; omega]; decide
  exact Finset.notMem_empty (2 : Fin 4) (hred ▸ h2)

/-- Reduction witness on `Fin 4`: deleting `{2, 3}` from `Equiv.swap 0 1` is non-identity. -/
theorem reducePerm_finFour_witness :
    reducePerm ({2, 3} : Finset (Fin 4)) (Equiv.swap (0 : Fin 4) 1) ≠ 1 := fun h ↦
  absurd (DFunLike.congr_fun (reducePerm_injective_of_eqOn (A := {2, 3}) (u := 1)
    (by decide) (fun _ _ ↦ rfl) (h.trans (reducePerm_one _).symm)) 0) (by decide)

end Witnesses

end Equiv.Perm
