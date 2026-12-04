module

public import PaperLib.GroupTheory.Automorphism.RoseNorm

import Mathlib.Tactic.Group

/-!
# Algebraic Relations and Signed-Permutation Equivariance of Whitehead Cut Automorphisms

This module develops the general-rank calculus of Whitehead cuts, geometric Whitehead cuts,
Whitehead cut automorphisms `FreeGroup.whiteheadAut`, and signed-permutation automorphisms
`FreeGroup.signedPermAut` on `FreeGroup (Fin g)`:

1. **Closure of Whitehead cuts and geometric Whitehead cuts**: complementation
   (`FreeGroup.IsWhiteheadCut.compl_bar`, `FreeGroup.IsGeometricWhiteheadCut.compl_bar`), cut
   inversion (`FreeGroup.IsWhiteheadCut.inv_cut`, `FreeGroup.IsGeometricWhiteheadCut.inv_cut`),
   same-set letter replacement (`FreeGroup.IsWhiteheadCut.fst_ne_of_same_set`,
   `FreeGroup.IsWhiteheadCut.insert_bar_erase_of_ne`,
   `FreeGroup.IsGeometricWhiteheadCut.insert_bar_erase_of_ne`), and disjoint absorption/union
   (`FreeGroup.IsWhiteheadCut.union_erase_of_disjoint`, `FreeGroup.isGeometric_case2`,
   `FreeGroup.isGeometric_case3a`).
2. **Exact identities in $\mathrm{Aut}(F_g)$**: singleton triviality
   (`FreeGroup.whiteheadAut_singleton`), explicit inversion (`FreeGroup.whiteheadAut_symm_eq`),
   complement conjugation (`FreeGroup.whiteheadAut_compl_eq_trans_conj`), same-letter additivity
   (`FreeGroup.whiteheadAut_trans_same_letter`), disjoint commutativity and absorption
   (`FreeGroup.whiteheadAut_comm_of_disjoint`,
   `FreeGroup.whiteheadAut_inv_trans_of_disjoint_bar_mem`), and same-set letter exchange via
   `FreeGroup.signedSwapSign` (`FreeGroup.whiteheadAut_same_set_change_letter`).
3. **Signed-permutation equivariance, norm preservation, and automatic geometricity**: signed
   generator equivalences `FreeGroup.signedPermLetter`, conjugation equivariance
   (`FreeGroup.signedPermAut_trans_whiteheadAut`), `FreeGroup.cyclicNorm` and `FreeGroup.roseNorm`
   invariance (`FreeGroup.cyclicNorm_signedPermAut`, `FreeGroup.roseNorm_trans_signedPermAut`,
   `FreeGroup.roseNorm_trans_whiteheadAut_compl`), and automatic geometricity of norm-changing cuts
   (`FreeGroup.IsWhiteheadCut.isGeometric_of_roseNorm_ne`), with witnesses on `FreeGroup (Fin 2)`.

## Main declarations

- `FreeGroup.IsWhiteheadCut.compl_bar`, `FreeGroup.IsGeometricWhiteheadCut.compl_bar`,
  `FreeGroup.IsWhiteheadCut.inv_cut`, `FreeGroup.IsGeometricWhiteheadCut.inv_cut`,
  `FreeGroup.isGeometric_case2`, `FreeGroup.isGeometric_case3a`: closure of Whitehead cuts and
  geometric Whitehead cuts under complementation, inversion, and disjoint absorption/union.
- `FreeGroup.whiteheadAut_singleton`, `FreeGroup.whiteheadAut_symm_eq`,
  `FreeGroup.whiteheadAut_compl_eq_trans_conj`, `FreeGroup.whiteheadAut_trans_same_letter`,
  `FreeGroup.whiteheadAut_comm_of_disjoint`,
  `FreeGroup.whiteheadAut_inv_trans_of_disjoint_bar_mem`, `FreeGroup.signedSwapSign`,
  `FreeGroup.whiteheadAut_same_set_change_letter`: algebraic relations among Whitehead cut
  automorphisms in $\mathrm{Aut}(F_g)$.
- `FreeGroup.signedPermLetter`, `FreeGroup.IsWhiteheadCut.map_signedPermLetter`,
  `FreeGroup.IsGeometricWhiteheadCut.map_signedPermLetter`,
  `FreeGroup.signedPermAut_trans_whiteheadAut`, `FreeGroup.cyclicNorm_signedPermAut`,
  `FreeGroup.roseNorm_trans_signedPermAut`, `FreeGroup.roseNorm_trans_whiteheadAut_compl`,
  `FreeGroup.IsWhiteheadCut.isGeometric_of_roseNorm_ne`: signed-permutation equivariance, norm
  preservation, and automatic geometricity of norm-changing Whitehead cuts.
-/

@[expose] public section

namespace FreeGroup

/-! ### Complement, Inverse, Exchange, and Disjoint-Union Closure of Whitehead Cuts -/

section WhiteheadCutClosure

private lemma card_fin_prod_bool (g : ℕ) : Fintype.card (Fin g × Bool) = 2 * g := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Complement symmetry of `FreeGroup.IsWhiteheadCut`: if $(A, a)$ is a Whitehead cut on
$\mathrm{Fin}\,g \times \mathrm{Bool}$, then $(A^c, \bar{a})$ is a Whitehead cut. -/
theorem IsWhiteheadCut.compl_bar {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsWhiteheadCut A a) : IsWhiteheadCut (Aᶜ) (SignedGen.bar a) := by
  rw [isWhiteheadCut_iff] at ha ⊢
  exact ⟨Finset.mem_compl.mpr ha.2,
    by rw [SignedGen.bar_bar, Finset.mem_compl, not_not]; exact ha.1⟩

/-- Complement symmetry of `FreeGroup.IsGeometricWhiteheadCut`: if $(A, a)$ is a geometric
Whitehead cut ($2 \le |A| \le 2g - 2$), then $(A^c, \bar{a})$ is a geometric Whitehead cut. -/
theorem IsGeometricWhiteheadCut.compl_bar {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) : IsGeometricWhiteheadCut (Aᶜ) (SignedGen.bar a) := by
  rw [isGeometricWhiteheadCut_iff] at ha ⊢
  have hc := Finset.card_compl A; have hu := card_fin_prod_bool g
  have h1 := ha.2.1; have h2 := ha.2.2
  exact ⟨ha.1.compl_bar, by omega, by omega⟩

/-- For every subset $A \subseteq \mathrm{Fin}\,g \times \mathrm{Bool}$ and signed generator $a$,
$((A \setminus \{a\}) \cup \{\bar{a}\}, \bar{a})$ is a Whitehead cut at $\bar{a}$. -/
theorem IsWhiteheadCut.inv_cut {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool} :
    IsWhiteheadCut (insert (SignedGen.bar a) (A.erase a)) (SignedGen.bar a) := by
  rw [isWhiteheadCut_iff]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  rw [SignedGen.bar_bar, Finset.mem_insert, not_or]
  exact ⟨(SignedGen.bar_ne_self a).symm, Finset.notMem_erase a A⟩

/-- Inverse closure of `FreeGroup.IsGeometricWhiteheadCut`: if $(A, a)$ is a geometric Whitehead
cut, then $((A \setminus \{a\}) \cup \{\bar{a}\}, \bar{a})$ is a geometric Whitehead cut of the
same cardinality. -/
theorem IsGeometricWhiteheadCut.inv_cut {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) :
    IsGeometricWhiteheadCut (insert (SignedGen.bar a) (A.erase a)) (SignedGen.bar a) := by
  rw [isGeometricWhiteheadCut_iff] at ha ⊢; rw [isWhiteheadCut_iff] at ha
  have hnot : SignedGen.bar a ∉ A.erase a := fun h ↦ ha.1.2 (Finset.mem_of_mem_erase h)
  have hcard : (insert (SignedGen.bar a) (A.erase a)).card = A.card := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha.1.1]
    have := ha.2.1; omega
  exact ⟨IsWhiteheadCut.inv_cut, hcard ▸ ha.2.1, hcard ▸ ha.2.2⟩

/-- Two distinct Whitehead cut letters $a_1 \ne b$ on the same cut set $B$ have distinct underlying
generator indices $a_1.1 \ne b.1$. -/
theorem IsWhiteheadCut.fst_ne_of_same_set {g : ℕ} {B : Finset (Fin g × Bool)}
    {a₁ b : Fin g × Bool} (ha₁ : IsWhiteheadCut B a₁) (hb : IsWhiteheadCut B b) (hne : a₁ ≠ b) :
    a₁.1 ≠ b.1 := fun h ↦ by
  rw [isWhiteheadCut_iff] at ha₁ hb
  rcases (SignedGen.fst_eq_iff_eq_or_eq_bar a₁ b).mp h with rfl | rfl
  · exact hne rfl
  · exact hb.2 (by simpa using ha₁.1)

/-- Replacing a signed generator $a_1 \ne b$ by $\bar{a}_1$ in a Whitehead cut $(B, b)$ preserves
`FreeGroup.IsWhiteheadCut` at cut letter $b$. -/
theorem IsWhiteheadCut.insert_bar_erase_of_ne {g : ℕ} {B : Finset (Fin g × Bool)}
    {a₁ b : Fin g × Bool} (hb : IsWhiteheadCut B b) (hne : a₁ ≠ b) :
    IsWhiteheadCut (insert (SignedGen.bar a₁) (B.erase a₁)) b := by
  rw [isWhiteheadCut_iff] at hb ⊢
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb.1⟩), ?_⟩
  rw [Finset.mem_insert, not_or]
  exact ⟨fun h ↦ hne (by rw [← SignedGen.bar_bar a₁, ← h, SignedGen.bar_bar]),
    fun h ↦ hb.2 (Finset.mem_of_mem_erase h)⟩

/-- If $(B, a_1)$ is a Whitehead cut and $(B, b)$ is a geometric Whitehead cut with $a_1 \ne b$,
then $((B \setminus \{a_1\}) \cup \{\bar{a}_1\}, b)$ is a geometric Whitehead cut. -/
theorem IsGeometricWhiteheadCut.insert_bar_erase_of_ne {g : ℕ} {B : Finset (Fin g × Bool)}
    {a₁ b : Fin g × Bool} (ha₁ : IsWhiteheadCut B a₁) (hb : IsGeometricWhiteheadCut B b)
    (hne : a₁ ≠ b) : IsGeometricWhiteheadCut (insert (SignedGen.bar a₁) (B.erase a₁)) b := by
  rw [isGeometricWhiteheadCut_iff] at hb ⊢; rw [isWhiteheadCut_iff] at ha₁
  have hnot : SignedGen.bar a₁ ∉ B.erase a₁ := fun h ↦ ha₁.2 (Finset.mem_of_mem_erase h)
  have hcard : (insert (SignedGen.bar a₁) (B.erase a₁)).card = B.card := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha₁.1]
    have := hb.2.1; omega
  exact ⟨hb.1.insert_bar_erase_of_ne hne, hcard ▸ hb.2.1, hcard ▸ hb.2.2⟩

/-- If $(A, a)$ is a Whitehead cut disjoint from $B$ with $b \in B$ and $\bar{a} \notin B$, then
$((A \cup B) \setminus \{b\}, a)$ is a Whitehead cut. -/
theorem IsWhiteheadCut.union_erase_of_disjoint {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : b ∈ B)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) : IsWhiteheadCut ((A ∪ B).erase b) a := by
  rw [isWhiteheadCut_iff] at ha ⊢
  exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisj ha.1 (h ▸ hb),
    Finset.mem_union_left B ha.1⟩,
    fun h ↦ (Finset.mem_union.mp (Finset.mem_of_mem_erase h)).elim ha.2 haB⟩

/-- Disjoint absorption closure of `FreeGroup.IsGeometricWhiteheadCut`: if $(A, a)$ and $(B, b)$
are disjoint geometric Whitehead cuts with $\bar{a} \notin B$, then $((A \cup B) \setminus \{b\},
a)$ is a geometric Whitehead cut. -/
theorem isGeometric_case2 {g : ℕ} {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) :
    IsGeometricWhiteheadCut ((A ∪ B).erase b) a := by
  rw [isGeometricWhiteheadCut_iff] at ha hb ⊢
  have hb_in : b ∈ B := (isWhiteheadCut_iff B b).mp hb.1 |>.1
  have hcut := ha.1.union_erase_of_disjoint hb_in hdisj haB
  have hcard1 : ((A ∪ B).erase b).card + 1 = A.card + B.card := by
    rw [Finset.card_erase_add_one (Finset.mem_union_right A hb_in),
      Finset.card_union_of_disjoint hdisj]
  have hsub_compl : ({b, SignedGen.bar a} : Finset (Fin g × Bool)) ⊆ ((A ∪ B).erase b)ᶜ := by
    intro x hx; rw [Finset.mem_compl]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.notMem_erase x _
    · rw [Finset.mem_singleton.mp hx']; exact (isWhiteheadCut_iff _ _).mp hcut |>.2
  have hp := Finset.card_pair (fun h ↦ haB (h ▸ hb_in) : b ≠ SignedGen.bar a)
  have hm := Finset.card_le_card hsub_compl
  have hc := Finset.card_compl ((A ∪ B).erase b); have hu := card_fin_prod_bool g
  have h1 := ha.2.1; have h2 := hb.2.1
  exact ⟨hcut, by omega, by omega⟩

/-- Opposite-letter disjoint union closure of `FreeGroup.IsGeometricWhiteheadCut`: if $(A, a)$ and
$(B, \bar{a})$ are disjoint geometric Whitehead cuts with $A \cup B \ne \mathrm{Finset.univ}$, then
$((A \setminus \{a\}) \cup B, \bar{a})$ is a geometric Whitehead cut. -/
theorem isGeometric_case3a {g : ℕ} {A B : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B (SignedGen.bar a))
    (hdisj : Disjoint A B) (hne_univ : A ∪ B ≠ Finset.univ) :
    IsGeometricWhiteheadCut (A.erase a ∪ B) (SignedGen.bar a) := by
  rw [isGeometricWhiteheadCut_iff] at ha hb ⊢
  have ha_in : a ∈ A := (isWhiteheadCut_iff A a).mp ha.1 |>.1
  have hbara_in : SignedGen.bar a ∈ B := (isWhiteheadCut_iff B (SignedGen.bar a)).mp hb.1 |>.1
  have ha_notB : a ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj ha_in h
  have hcut : IsWhiteheadCut (A.erase a ∪ B) (SignedGen.bar a) := by
    rw [isWhiteheadCut_iff]; refine ⟨Finset.mem_union_right _ hbara_in, ?_⟩
    rw [SignedGen.bar_bar, Finset.mem_union, not_or]; exact ⟨Finset.notMem_erase a A, ha_notB⟩
  have hcard1 : (A.erase a ∪ B).card + 1 = A.card + B.card := by
    rw [Finset.card_union_of_disjoint (hdisj.mono_left (Finset.erase_subset a A))]
    have her := Finset.card_erase_add_one ha_in; omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A ∪ B := by
    by_contra hall; push Not at hall; exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hsub_compl : ({z, a} : Finset (Fin g × Bool)) ⊆ (A.erase a ∪ B)ᶜ := by
    intro x hx; rw [Finset.mem_compl, Finset.mem_union, not_or]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨fun h ↦ hz (Finset.mem_union_left B (Finset.mem_of_mem_erase h)),
        fun h ↦ hz (Finset.mem_union_right A h)⟩
    · rw [Finset.mem_singleton.mp hx']; exact ⟨Finset.notMem_erase a A, ha_notB⟩
  have hp := Finset.card_pair (fun h ↦ hz (h ▸ Finset.mem_union_left B ha_in) : z ≠ a)
  have hm := Finset.card_le_card hsub_compl
  have hc := Finset.card_compl (A.erase a ∪ B); have hu := card_fin_prod_bool g
  have h1 := ha.2.1; have h2 := hb.2.1
  exact ⟨hcut, by omega, by omega⟩

end WhiteheadCutClosure

/-! ### Exact Algebraic Identities Among Whitehead Cut Automorphisms -/

section WhiteheadAutIdentities

private lemma apply_of_eq_of_mk_singleton_eq {α : Type*} {Φ Ψ : MulAut (FreeGroup α)}
    (s : α × Bool) (h : Φ (mk [s]) = Ψ (mk [s])) : Φ (of s.1) = Ψ (of s.1) := by
  rcases s with ⟨i, _ | _⟩
  · rw [mk_singleton_eq] at h; simpa using h
  · simpa [mk_singleton_eq] using h

private lemma mk_singleton_beq_true {α : Type*} (s : α × Bool) :
    mk [(s.1, s.2 == true)] = mk [s] := by rcases s with ⟨_, _ | _⟩ <;> rfl

private lemma mul_sandwich_assoc {G : Type*} [Semigroup G] (l₁ l₂ x r₂ r₁ : G) :
    l₁ * (l₂ * x * r₂) * r₁ = (l₁ * l₂) * x * (r₂ * r₁) := by simp only [mul_assoc]

private lemma map_ite_one_eq {G : Type*} [Monoid G] (Φ : MulAut G) {u : G} (hu : Φ u = u)
    (P : Prop) [Decidable P] : Φ (if P then u else 1) = if P then u else 1 := by
  split_ifs <;> simp [hu]

private lemma ite_mul_ite_or {G : Type*} [Monoid G] {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : ¬ (P ∧ Q)) (u : G) :
    (if P then u else 1) * (if Q then u else 1) = if P ∨ Q then u else 1 := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact (hPQ ⟨hP, hQ⟩).elim
  all_goals simp [hP, hQ]

private lemma ite_mul_ite_or_rev {G : Type*} [Monoid G] {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : ¬ (P ∧ Q)) (u : G) :
    (if Q then u else 1) * (if P then u else 1) = if P ∨ Q then u else 1 := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact (hPQ ⟨hP, hQ⟩).elim
  all_goals simp [hP, hQ]

private lemma ite_mul_ite_comm {G : Type*} [Monoid G] {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : ¬ (P ∧ Q)) (u v : G) :
    (if P then u else 1) * (if Q then v else 1) = (if Q then v else 1) * (if P then u else 1) := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact (hPQ ⟨hP, hQ⟩).elim
  all_goals simp [hP, hQ]

private lemma ite_absorb_left {G : Type*} [Group G] (Φ : MulAut G) {P Q : Prop}
    [Decidable P] [Decidable Q] (hPQ : ¬ (P ∧ Q)) {u v : G} (hv : Φ v = v * u⁻¹) :
    (if P then u else 1) * (if Q then v else 1) =
      Φ (if Q then v else 1) * (if P ∨ Q then u else 1) := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact (hPQ ⟨hP, hQ⟩).elim
  · simp [hP, hQ]
  · simp only [hP, hQ, false_or, ↓reduceIte, one_mul, hv]; group
  · simp [hP, hQ]

private lemma ite_absorb_right {G : Type*} [Group G] (Φ : MulAut G) {P Q : Prop}
    [Decidable P] [Decidable Q] (hPQ : ¬ (P ∧ Q)) {u v : G} (hv : Φ v = v * u⁻¹) :
    (if Q then v⁻¹ else 1) * (if P then u⁻¹ else 1) =
      (if P ∨ Q then u⁻¹ else 1) * Φ (if Q then v⁻¹ else 1) := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact (hPQ ⟨hP, hQ⟩).elim
  · simp [hP, hQ]
  · simp only [hP, hQ, false_or, ↓reduceIte, mul_one, _root_.map_inv, hv]; group
  · simp [hP, hQ]

/-- Every Whitehead cut automorphism `whiteheadAut A a` fixes its own cut letter `mk [a]`. -/
@[simp, grind =] theorem whiteheadAut_mk_singleton_cut {g : ℕ} (A : Finset (Fin g × Bool))
    (a : Fin g × Bool) : whiteheadAut A a (mk [a]) = mk [a] := by
  rw [mk_singleton_eq]; cases a.2 <;> simp

/-- The singleton Whitehead cut automorphism `whiteheadAut {a} a` is the identity automorphism of
`FreeGroup (Fin g)`. -/
@[simp, grind =] theorem whiteheadAut_singleton {g : ℕ} (a : Fin g × Bool) :
    whiteheadAut ({a} : Finset (Fin g × Bool)) a = MulEquiv.refl (FreeGroup (Fin g)) :=
  mulAut_ext_of fun i ↦ by
    rw [whiteheadAut_of, whiteheadGenImg_def, MulEquiv.refl_apply]
    by_cases hi : i = a.1
    · simp [hi]
    · have hnt : (i, true) ∉ ({a} : Finset (Fin g × Bool)) :=
        Finset.notMem_singleton.mpr fun h ↦ hi (congrArg Prod.fst h)
      have hnf : (i, false) ∉ ({a} : Finset (Fin g × Bool)) :=
        Finset.notMem_singleton.mpr fun h ↦ hi (congrArg Prod.fst h)
      simp [hi, hnt, hnf]

/-- Explicit inverse formula for `FreeGroup.whiteheadAut`: the inverse of `whiteheadAut A a` is
`whiteheadAut (insert (SignedGen.bar a) (A.erase a)) (SignedGen.bar a)`. -/
theorem whiteheadAut_symm_eq {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    (whiteheadAut A a).symm =
      whiteheadAut (insert (SignedGen.bar a) (A.erase a)) (SignedGen.bar a) :=
  mulAut_ext_of fun i ↦ by
    rw [whiteheadAut_symm_of, whiteheadAut_of, whiteheadGenImg_def, whiteheadGenImg_def,
      SignedGen.bar_fst]
    by_cases hi : i = a.1
    · simp [hi]
    · have hmem : ∀ b : Bool, (i, b) ∈ insert (SignedGen.bar a) (A.erase a) ↔ (i, b) ∈ A :=
        fun b ↦ by
          have hne1 : (i, b) ≠ SignedGen.bar a := fun h ↦ hi (congrArg Prod.fst h)
          have hne2 : (i, b) ≠ a := fun h ↦ hi (congrArg Prod.fst h)
          simp [Finset.mem_insert, Finset.mem_erase, hne1, hne2]
      have ha_eq : ((SignedGen.bar a).2 == true) = (a.2 == false) := by
        rcases a with ⟨_, _ | _⟩ <;> rfl
      simp only [hi, ↓reduceIte, hmem, ha_eq]

/-- Complement conjugation identity: `whiteheadAut (Aᶜ) (SignedGen.bar a)` equals `whiteheadAut A a`
followed by inner conjugation by `(mk [a])⁻¹`. -/
theorem whiteheadAut_compl_eq_trans_conj {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    whiteheadAut (Aᶜ) (SignedGen.bar a) =
      (whiteheadAut A a).trans (MulAut.conj (mk [a])⁻¹) :=
  mulAut_ext_of fun i ↦ by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, whiteheadAut_of, whiteheadAut_of,
      whiteheadGenImg_def, whiteheadGenImg_def]
    have hbar_mk : mk [((SignedGen.bar a).1, (SignedGen.bar a).2 == true)] = (mk [a])⁻¹ := by
      rw [mk_singleton_beq_true, mk_singleton_bar]
    rw [hbar_mk, mk_singleton_beq_true, SignedGen.bar_fst]
    by_cases hi : i = a.1
    · subst hi; simp only [↓reduceIte]
      rcases a with ⟨ai, _ | _⟩ <;>
        (simp only [mk_singleton_eq, Bool.false_eq_true, ↓reduceIte]; group)
    · simp only [hi, ↓reduceIte, Finset.mem_compl]
      by_cases ht : (i, true) ∈ A <;> by_cases hf : (i, false) ∈ A <;>
        (simp only [ht, hf, not_true_eq_false, not_false_eq_true, ↓reduceIte]; group)

/-- Same-letter union additivity: if `A.erase a` and `B.erase a` are disjoint, then composing
`whiteheadAut A a` with `whiteheadAut B a` yields `whiteheadAut (A ∪ B) a`. -/
theorem whiteheadAut_trans_same_letter {g : ℕ} {A B : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hdisj : Disjoint (A.erase a) (B.erase a)) :
    (whiteheadAut A a).trans (whiteheadAut B a) = whiteheadAut (A ∪ B) a :=
  mulAut_ext_of fun i ↦ by
    rw [MulEquiv.trans_apply]
    by_cases hi : i = a.1
    · subst hi; simp [whiteheadAut_of]
    · have hnot_both : ∀ s : Bool, ¬ ((i, s) ∈ A ∧ (i, s) ∈ B) := fun s ⟨hA, hB⟩ ↦ by
        have hne : (i, s) ≠ a := fun h ↦ hi (congrArg Prod.fst h)
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_erase.mpr ⟨hne, hA⟩) (Finset.mem_erase.mpr ⟨hne, hB⟩)
      have hfix_inv : whiteheadAut B a (mk [a])⁻¹ = (mk [a])⁻¹ := by
        rw [_root_.map_inv, whiteheadAut_mk_singleton_cut]
      rw [whiteheadAut_of, whiteheadAut_of, whiteheadGenImg_def, whiteheadGenImg_def]
      simp only [hi, ↓reduceIte, mk_singleton_beq_true, _root_.map_mul, whiteheadAut_of,
        whiteheadGenImg_def, Finset.mem_union]
      rw [mul_sandwich_assoc, map_ite_one_eq _ (whiteheadAut_mk_singleton_cut B a),
        map_ite_one_eq _ hfix_inv, ite_mul_ite_or (hnot_both true),
        ite_mul_ite_or_rev (hnot_both false)]

private lemma whiteheadAut_mk_singleton_of_disjoint_notMem {g : ℕ}
    {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) :
    whiteheadAut B b (mk [a]) = mk [a] := by
  rw [whiteheadAut_mk_singleton hb a]
  have ha_in : a ∈ A := (isWhiteheadCut_iff A a).mp ha |>.1
  have h1 : a ∉ B.erase b :=
    fun h ↦ Finset.disjoint_left.mp hdisj ha_in (Finset.mem_of_mem_erase h)
  have h2 : SignedGen.bar a ∉ B.erase b := fun h ↦ haB (Finset.mem_of_mem_erase h)
  simp [h1, h2]

private lemma fst_ne_of_disjoint_notMem {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) :
    a.1 ≠ b.1 := fun h ↦ by
  have ha_in : a ∈ A := (isWhiteheadCut_iff A a).mp ha |>.1
  have hb_in : b ∈ B := (isWhiteheadCut_iff B b).mp hb |>.1
  rcases (SignedGen.fst_eq_iff_eq_or_eq_bar a b).mp h with rfl | rfl
  · exact Finset.disjoint_left.mp hdisj ha_in hb_in
  · exact haB (by simpa using hb_in)

private lemma whiteheadAut_of_fst_of_disjoint_notMem {g : ℕ}
    {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) :
    whiteheadAut B b (of a.1) = of a.1 :=
  apply_of_eq_of_mk_singleton_eq (Ψ := MulEquiv.refl _) a
    (whiteheadAut_mk_singleton_of_disjoint_notMem ha hb hdisj haB)

/-- Disjoint commutativity: if $(A, a)$ and $(B, b)$ are disjoint Whitehead cuts satisfying
$\bar{a} \notin B$ and $\bar{b} \notin A$, then `whiteheadAut A a` and `whiteheadAut B b`
commute. -/
theorem whiteheadAut_comm_of_disjoint {g : ℕ} {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) (hbA : SignedGen.bar b ∉ A) :
    (whiteheadAut A a).trans (whiteheadAut B b) =
      (whiteheadAut B b).trans (whiteheadAut A a) := by
  have hfixA_b := whiteheadAut_mk_singleton_of_disjoint_notMem hb ha hdisj.symm hbA
  have hfixB_a := whiteheadAut_mk_singleton_of_disjoint_notMem ha hb hdisj haB
  have hfixA_bi : whiteheadAut A a (mk [b])⁻¹ = (mk [b])⁻¹ := by rw [_root_.map_inv, hfixA_b]
  have hfixB_ai : whiteheadAut B b (mk [a])⁻¹ = (mk [a])⁻¹ := by rw [_root_.map_inv, hfixB_a]
  refine mulAut_ext_of fun i ↦ ?_
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  by_cases hia : i = a.1
  · subst hia
    rw [whiteheadAut_of, whiteheadGenImg_self,
      whiteheadAut_of_fst_of_disjoint_notMem ha hb hdisj haB, whiteheadAut_of, whiteheadGenImg_self]
  · by_cases hib : i = b.1
    · subst hib
      rw [whiteheadAut_of_fst_of_disjoint_notMem hb ha hdisj.symm hbA,
        whiteheadAut_of, whiteheadGenImg_self,
        whiteheadAut_of_fst_of_disjoint_notMem hb ha hdisj.symm hbA]
    · rw [whiteheadAut_of, whiteheadAut_of, whiteheadGenImg_def, whiteheadGenImg_def]
      simp only [hia, hib, ↓reduceIte, mk_singleton_beq_true, _root_.map_mul, whiteheadAut_of,
        whiteheadGenImg_def]
      rw [mul_sandwich_assoc, mul_sandwich_assoc, map_ite_one_eq _ hfixB_a,
        map_ite_one_eq _ hfixB_ai, map_ite_one_eq _ hfixA_b, map_ite_one_eq _ hfixA_bi,
        ite_mul_ite_comm (P := (i, true) ∈ A) (Q := (i, true) ∈ B)
          (fun ⟨hA, hB⟩ ↦ Finset.disjoint_left.mp hdisj hA hB),
        ite_mul_ite_comm (P := (i, false) ∈ B) (Q := (i, false) ∈ A)
          (fun ⟨hB, hA⟩ ↦ Finset.disjoint_left.mp hdisj hA hB)]

/-- Disjoint absorption identity: if $(A, a)$ and $(B, b)$ are disjoint Whitehead cuts with
$\bar{a} \notin B$ and $\bar{b} \in A$, then composing `whiteheadAut A a` with `whiteheadAut B b`
equals composing `whiteheadAut B b` with `whiteheadAut ((A ∪ B).erase b) a`. -/
theorem whiteheadAut_inv_trans_of_disjoint_bar_mem {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) (hbA : SignedGen.bar b ∈ A) :
    (whiteheadAut A a).trans (whiteheadAut B b) =
      (whiteheadAut B b).trans (whiteheadAut ((A ∪ B).erase b) a) := by
  have hab_fst := fst_ne_of_disjoint_notMem ha hb hdisj haB
  have hb_in : b ∈ B := (isWhiteheadCut_iff B b).mp hb |>.1
  have hC : IsWhiteheadCut ((A ∪ B).erase b) a := ha.union_erase_of_disjoint hb_in hdisj haB
  have hfixB_a := whiteheadAut_mk_singleton_of_disjoint_notMem ha hb hdisj haB
  have hfixB_ai : whiteheadAut B b (mk [a])⁻¹ = (mk [a])⁻¹ := by rw [_root_.map_inv, hfixB_a]
  have hA_b : whiteheadAut A a (mk [b]) = mk [b] * (mk [a])⁻¹ := by
    rw [whiteheadAut_mk_singleton ha b]
    have h1 : b ∉ A.erase a :=
      fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hb_in
    have h2 : SignedGen.bar b ∈ A.erase a :=
      Finset.mem_erase.mpr ⟨fun h ↦ hab_fst (congrArg Prod.fst h).symm, hbA⟩
    simp only [h1, h2, ↓reduceIte, one_mul]
  have hC_b : whiteheadAut ((A ∪ B).erase b) a (mk [b]) = mk [b] * (mk [a])⁻¹ := by
    rw [whiteheadAut_mk_singleton hC b]
    have h1 : b ∉ ((A ∪ B).erase b).erase a :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have h2 : SignedGen.bar b ∈ ((A ∪ B).erase b).erase a :=
      Finset.mem_erase.mpr ⟨fun h ↦ hab_fst (congrArg Prod.fst h).symm,
        Finset.mem_erase.mpr ⟨SignedGen.bar_ne_self b, Finset.mem_union_left B hbA⟩⟩
    simp only [h1, h2, ↓reduceIte, one_mul]
  refine mulAut_ext_of fun i ↦ ?_
  by_cases hia : i = a.1
  · subst hia
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, whiteheadAut_of, whiteheadGenImg_self,
      whiteheadAut_of_fst_of_disjoint_notMem ha hb hdisj haB, whiteheadAut_of, whiteheadGenImg_self]
  · by_cases hib : i = b.1
    · subst hib
      apply apply_of_eq_of_mk_singleton_eq b
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hA_b, _root_.map_mul, _root_.map_inv,
        whiteheadAut_mk_singleton_cut, hfixB_a, hC_b]
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
      have hmemC : ∀ s : Bool, (i, s) ∈ (A ∪ B).erase b ↔ (i, s) ∈ A ∨ (i, s) ∈ B := fun s ↦ by
        rw [Finset.mem_erase, Finset.mem_union]
        exact and_iff_right fun h ↦ hib (congrArg Prod.fst h)
      rw [whiteheadAut_of, whiteheadAut_of, whiteheadGenImg_def, whiteheadGenImg_def]
      simp only [hia, hib, ↓reduceIte, mk_singleton_beq_true, _root_.map_mul, whiteheadAut_of,
        whiteheadGenImg_def, hmemC]
      rw [mul_sandwich_assoc, mul_sandwich_assoc, map_ite_one_eq _ hfixB_a,
        map_ite_one_eq _ hfixB_ai,
        ite_absorb_left _ (fun ⟨hA, hB⟩ ↦ Finset.disjoint_left.mp hdisj hA hB) hC_b,
        ite_absorb_right _ (fun ⟨hA, hB⟩ ↦ Finset.disjoint_left.mp hdisj hA hB) hC_b]

/-! ### Signed-Swap Sign Function and Same-Set Cut-Letter Exchange -/

/-- Sign pattern $\eta : \mathrm{Fin}\,g \to \mathrm{Bool}$ associated to signed generators $a, b$
so that, when $a.1 \ne b.1$, `signedPermAut (Equiv.swap a.1 b.1) (signedSwapSign a b)` sends
`mk [b]` to `mk [a]`, `mk [SignedGen.bar a]` to `mk [b]`, and fixes `of i` for $i \notin \{a.1,
b.1\}$. -/
def signedSwapSign {g : ℕ} (a b : Fin g × Bool) (i : Fin g) : Bool :=
  if i = a.1 then !a.2 == b.2 else if i = b.1 then a.2 == b.2 else true

/-- Definitional formula for `FreeGroup.signedSwapSign`. -/
lemma signedSwapSign_def {g : ℕ} (a b : Fin g × Bool) (i : Fin g) :
    signedSwapSign a b i =
      if i = a.1 then !a.2 == b.2 else if i = b.1 then a.2 == b.2 else true := rfl

/-- Evaluation of `FreeGroup.signedSwapSign a b` at the first generator index `a.1`. -/
@[simp, grind =] lemma signedSwapSign_fst_left {g : ℕ} (a b : Fin g × Bool) :
    signedSwapSign a b a.1 = (!a.2 == b.2) := by simp [signedSwapSign_def]

/-- Evaluation of `FreeGroup.signedSwapSign a b` at `b.1` when `b.1 ≠ a.1`. -/
@[simp, grind =] lemma signedSwapSign_fst_right {g : ℕ} {a b : Fin g × Bool} (hne : b.1 ≠ a.1) :
    signedSwapSign a b b.1 = (a.2 == b.2) := by simp [signedSwapSign_def, hne]

/-- `FreeGroup.signedSwapSign a b` evaluates to `true` away from `a.1` and `b.1`. -/
@[simp, grind =] lemma signedSwapSign_of_ne {g : ℕ} {a b : Fin g × Bool} {i : Fin g}
    (hia : i ≠ a.1) (hib : i ≠ b.1) : signedSwapSign a b i = true := by
  simp [signedSwapSign_def, hia, hib]

/-- When $a_1.1 \ne b.1$, the signed swap `signedPermAut (Equiv.swap a₁.1 b.1)
(signedSwapSign (SignedGen.bar a₁) b)` sends `mk [b]` to `(mk [a₁])⁻¹`. -/
theorem signedPermAut_swap_signedSwapSign_right {g : ℕ} {a₁ b : Fin g × Bool} (hab : a₁.1 ≠ b.1) :
    signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b) (mk [b]) =
      (mk [a₁])⁻¹ := by
  rcases a₁ with ⟨ai, _ | _⟩ <;> rcases b with ⟨bi, _ | _⟩ <;>
    simp [signedSwapSign_def, Equiv.swap_apply_right, hab.symm, mk_singleton_eq, signedPermAut_of]

/-- The signed swap `signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b)`
sends `mk [a₁]` to `mk [b]`. -/
theorem signedPermAut_swap_signedSwapSign_left {g : ℕ} (a₁ b : Fin g × Bool) :
    signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b) (mk [a₁]) =
      mk [b] := by
  rcases a₁ with ⟨ai, _ | _⟩ <;> rcases b with ⟨bi, _ | _⟩ <;>
    simp [signedSwapSign_def, Equiv.swap_apply_left, mk_singleton_eq, signedPermAut_of]

/-- For every generator index $i$ distinct from $a_1.1$ and $b.1$, the signed swap
`signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b)` fixes `of i`. -/
theorem signedPermAut_swap_signedSwapSign_of_ne {g : ℕ} {a₁ b : Fin g × Bool} {i : Fin g}
    (hia : i ≠ a₁.1) (hib : i ≠ b.1) :
    signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b) (of i) = of i := by
  simp [signedPermAut_of, Equiv.swap_apply_of_ne_of_ne hia hib, signedSwapSign_def, hia, hib,
    mk_singleton_eq]

/-- Same-set cut-letter exchange identity: if $(B, a_1)$ and $(B, b)$ are Whitehead cuts on the
same set $B$ with $a_1 \ne b$, then `(whiteheadAut B a₁).symm.trans (whiteheadAut B b)` factors as
`whiteheadAut (insert (SignedGen.bar a₁) (B.erase a₁)) b` followed by the order-$4$ signed
transposition `signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b)`. -/
theorem whiteheadAut_same_set_change_letter {g : ℕ} {B : Finset (Fin g × Bool)}
    {a₁ b : Fin g × Bool} (ha₁ : IsWhiteheadCut B a₁) (hb : IsWhiteheadCut B b) (hne : a₁ ≠ b) :
    (whiteheadAut B a₁).symm.trans (whiteheadAut B b) =
      (whiteheadAut (insert (SignedGen.bar a₁) (B.erase a₁)) b).trans
        (signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b)) := by
  have hab_fst : a₁.1 ≠ b.1 := ha₁.fst_ne_of_same_set hb hne
  obtain ⟨ha_in, ha_out⟩ := (isWhiteheadCut_iff B a₁).mp ha₁
  obtain ⟨hb_in, hb_out⟩ := (isWhiteheadCut_iff B b).mp hb
  rw [whiteheadAut_symm_eq B a₁]
  set E := insert (SignedGen.bar a₁) (B.erase a₁)
  set τ := signedPermAut (Equiv.swap a₁.1 b.1) (signedSwapSign (SignedGen.bar a₁) b)
  have hτ_b : τ (mk [b]) = (mk [a₁])⁻¹ := signedPermAut_swap_signedSwapSign_right hab_fst
  have hτ_a₁ : τ (mk [a₁]) = mk [b] := signedPermAut_swap_signedSwapSign_left a₁ b
  have hB_bara₁ : whiteheadAut B b (mk [SignedGen.bar a₁]) = (mk [a₁])⁻¹ * (mk [b])⁻¹ := by
    rw [whiteheadAut_mk_singleton hb (SignedGen.bar a₁)]
    have h1 : SignedGen.bar a₁ ∉ B.erase b := fun h ↦ ha_out (Finset.mem_of_mem_erase h)
    have h2 : SignedGen.bar (SignedGen.bar a₁) ∈ B.erase b := by
      rw [SignedGen.bar_bar]; exact Finset.mem_erase.mpr ⟨hne, ha_in⟩
    simp only [h1, h2, ↓reduceIte, one_mul, mk_singleton_bar]
  have hB_bara₁_mk : whiteheadAut B b (mk [(a₁.1, (SignedGen.bar a₁).2 == true)]) =
      (mk [a₁])⁻¹ * (mk [b])⁻¹ := by
    change whiteheadAut B b (mk [((SignedGen.bar a₁).1, (SignedGen.bar a₁).2 == true)]) = _
    rw [mk_singleton_beq_true, hB_bara₁]
  refine mulAut_ext_of fun i ↦ ?_
  by_cases hia : i = a₁.1
  · subst hia; apply apply_of_eq_of_mk_singleton_eq a₁
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
    have hE_fix_a₁ : whiteheadAut E (SignedGen.bar a₁) (mk [a₁]) = mk [a₁] := by
      rcases a₁ with ⟨ai, _ | _⟩ <;> simp [mk_singleton_eq, whiteheadAut_of, whiteheadGenImg_def]
    have hB_a₁ : whiteheadAut B b (mk [a₁]) = mk [b] * mk [a₁] := by
      rw [whiteheadAut_mk_singleton hb a₁]
      have h1 : a₁ ∈ B.erase b := Finset.mem_erase.mpr ⟨hne, ha_in⟩
      have h2 : SignedGen.bar a₁ ∉ B.erase b := fun h ↦ ha_out (Finset.mem_of_mem_erase h)
      simp only [h1, h2, ↓reduceIte, mul_one]
    have hE_a₁ : whiteheadAut E b (mk [a₁]) = mk [a₁] * (mk [b])⁻¹ := by
      have hEb : IsWhiteheadCut E b := hb.insert_bar_erase_of_ne hne
      rw [whiteheadAut_mk_singleton hEb a₁]
      have h1 : a₁ ∉ E.erase b := fun h ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with heq | her
        · exact SignedGen.bar_ne_self a₁ heq.symm
        · exact Finset.notMem_erase a₁ B her
      have h2 : SignedGen.bar a₁ ∈ E.erase b :=
        Finset.mem_erase.mpr ⟨fun h ↦ hab_fst (by simpa using congrArg Prod.fst h),
          Finset.mem_insert_self _ _⟩
      simp only [h1, h2, ↓reduceIte, one_mul]
    rw [hE_fix_a₁, hB_a₁, hE_a₁, _root_.map_mul, _root_.map_inv, hτ_a₁, hτ_b, inv_inv]
  · by_cases hib : i = b.1
    · subst hib; apply apply_of_eq_of_mk_singleton_eq b
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
      have hE_b : whiteheadAut E (SignedGen.bar a₁) (mk [b]) = mk [SignedGen.bar a₁] * mk [b] := by
        have hEa : IsWhiteheadCut E (SignedGen.bar a₁) := IsWhiteheadCut.inv_cut
        rw [whiteheadAut_mk_singleton hEa b]
        have h1 : b ∈ E.erase (SignedGen.bar a₁) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hab_fst (by simpa using (congrArg Prod.fst h).symm),
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb_in⟩)⟩
        have h2 : SignedGen.bar b ∉ E.erase (SignedGen.bar a₁) := fun h ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h) with heq | her
          · exact hne.symm (by rw [← SignedGen.bar_bar b, heq, SignedGen.bar_bar])
          · exact hb_out (Finset.mem_of_mem_erase her)
        simp only [h1, h2, ↓reduceIte, mul_one]
      rw [hE_b, _root_.map_mul, hB_bara₁, whiteheadAut_mk_singleton_cut,
        whiteheadAut_mk_singleton_cut, hτ_b]; group
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
      have hmemE : ∀ s : Bool, (i, s) ∈ E ↔ (i, s) ∈ B := fun s ↦ by
        have hne1 : (i, s) ≠ SignedGen.bar a₁ := fun h ↦ hia (congrArg Prod.fst h)
        have hne2 : (i, s) ≠ a₁ := fun h ↦ hia (congrArg Prod.fst h)
        simp [E, Finset.mem_insert, Finset.mem_erase, hne1, hne2]
      have hτ_i : τ (of i) = of i := signedPermAut_swap_signedSwapSign_of_ne hia hib
      rw [whiteheadAut_of, whiteheadAut_of, whiteheadGenImg_def, whiteheadGenImg_def,
        SignedGen.bar_fst]
      simp only [hia, hib, ↓reduceIte, hmemE, mk_singleton_beq_true, _root_.map_mul, hτ_i,
        whiteheadAut_of, whiteheadGenImg_def]
      by_cases ht : (i, true) ∈ B <;> by_cases hf : (i, false) ∈ B
      · simp only [ht, hf, ↓reduceIte, _root_.map_inv, hB_bara₁_mk, hτ_b]; group
      · simp only [ht, hf, ↓reduceIte, _root_.map_one, hB_bara₁_mk, hτ_b]; group
      · simp only [ht, hf, ↓reduceIte, _root_.map_one, _root_.map_inv, hB_bara₁_mk, hτ_b]; group
      · simp only [ht, hf, ↓reduceIte, _root_.map_one]; group

end WhiteheadAutIdentities

/-! ### Signed-Permutation Equivariance, Norm Invariance, and Automatic Geometricity -/

section SignedPermEquivarianceAndNorm

/-- Signed-permutation equivalence $\pi_{\sigma, \varepsilon}$ on signed generators
$\mathrm{Fin}\,g \times \mathrm{Bool}$, sending $(i, b) \mapsto (\sigma(i), b == \varepsilon(i))$.
-/
def signedPermLetter {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    (Fin g × Bool) ≃ (Fin g × Bool) where
  toFun s := (σ s.1, s.2 == ε s.1)
  invFun s := (σ.symm s.1, s.2 == ε (σ.symm s.1))
  left_inv s := by rcases s with ⟨i, b⟩; simp
  right_inv s := by rcases s with ⟨i, b⟩; simp

/-- Definitional formula for the coercion of `FreeGroup.signedPermLetter σ ε`. -/
lemma signedPermLetter_def {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    ⇑(signedPermLetter σ ε) = fun s : Fin g × Bool ↦ (σ s.1, s.2 == ε s.1) := rfl

/-- Pointwise evaluation of `FreeGroup.signedPermLetter σ ε`. -/
@[simp, grind =] lemma signedPermLetter_apply {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (s : Fin g × Bool) : signedPermLetter σ ε s = (σ s.1, s.2 == ε s.1) := rfl

/-- Pointwise evaluation of `(FreeGroup.signedPermLetter σ ε).symm`. -/
@[simp, grind =] lemma signedPermLetter_symm_apply {g : ℕ} (σ : Equiv.Perm (Fin g))
    (ε : Fin g → Bool) (s : Fin g × Bool) :
    (signedPermLetter σ ε).symm s = (σ.symm s.1, s.2 == ε (σ.symm s.1)) := rfl

/-- The identity signed permutation induces the identity equivalence on `Fin g × Bool`. -/
@[simp, grind =] lemma signedPermLetter_refl (g : ℕ) :
    signedPermLetter (Equiv.refl (Fin g)) (fun _ ↦ true) = Equiv.refl (Fin g × Bool) := by
  ext ⟨i, b⟩ <;> simp

/-- Composition law for `FreeGroup.signedPermLetter` under `Equiv.trans`. -/
lemma signedPermLetter_trans {g : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin g)) (ε₁ ε₂ : Fin g → Bool) :
    (signedPermLetter σ₁ ε₁).trans (signedPermLetter σ₂ ε₂) =
      signedPermLetter (σ₁.trans σ₂) (fun i ↦ ε₁ i == ε₂ (σ₁ i)) := by
  ext ⟨i, b⟩
  · rfl
  · simp only [Equiv.trans_apply, signedPermLetter_apply]
    cases b <;> cases ε₁ i <;> cases ε₂ (σ₁ i) <;> rfl

/-- Explicit inverse formula for `FreeGroup.signedPermLetter`. -/
lemma signedPermLetter_symm {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    (signedPermLetter σ ε).symm = signedPermLetter σ.symm (fun j ↦ ε (σ.symm j)) := by
  ext ⟨i, b⟩ <;> rfl

/-- `FreeGroup.signedPermLetter` commutes with the formal bar involution `SignedGen.bar`. -/
theorem signedPermLetter_bar {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (s : Fin g × Bool) :
    signedPermLetter σ ε (SignedGen.bar s) = SignedGen.bar (signedPermLetter σ ε s) := by
  rcases s with ⟨i, b⟩
  rw [SignedGen.bar_mk, signedPermLetter_apply, signedPermLetter_apply, SignedGen.bar_mk]
  cases b <;> cases ε i <;> rfl

/-- Mapping a Whitehead cut $(A, a)$ by `FreeGroup.signedPermLetter σ ε` yields a Whitehead cut. -/
theorem IsWhiteheadCut.map_signedPermLetter {g : ℕ} {A : Finset (Fin g × Bool)}
    {a : Fin g × Bool} (ha : IsWhiteheadCut A a) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    IsWhiteheadCut (A.map (signedPermLetter σ ε).toEmbedding) (signedPermLetter σ ε a) := by
  rw [isWhiteheadCut_iff] at ha ⊢; refine ⟨Finset.mem_map_of_mem _ ha.1, ?_⟩
  rw [← signedPermLetter_bar, Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact ha.2

/-- Mapping a geometric Whitehead cut $(A, a)$ by `FreeGroup.signedPermLetter σ ε` yields a
geometric Whitehead cut. -/
theorem IsGeometricWhiteheadCut.map_signedPermLetter {g : ℕ} {A : Finset (Fin g × Bool)}
    {a : Fin g × Bool} (ha : IsGeometricWhiteheadCut A a)
    (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    IsGeometricWhiteheadCut (A.map (signedPermLetter σ ε).toEmbedding)
      (signedPermLetter σ ε a) := by
  rw [isGeometricWhiteheadCut_iff] at ha ⊢
  exact ⟨ha.1.map_signedPermLetter σ ε, by simpa using ha.2.1, by simpa using ha.2.2⟩

/-- Word-level equivariance of `FreeGroup.signedPermAut` on `FreeGroup.mk w` via
`FreeGroup.signedPermLetter`. -/
theorem signedPermAut_mk_map {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    ∀ w : List (Fin g × Bool),
      signedPermAut σ ε (mk w) = mk (w.map (signedPermLetter σ ε))
  | [] => by simp [← one_eq_mk]
  | s :: xs => by
      have hcons1 : mk (s :: xs) = mk [s] * mk xs := by rw [mul_mk, List.singleton_append]
      have hcons2 : mk ((s :: xs).map (signedPermLetter σ ε)) =
          mk [signedPermLetter σ ε s] * mk (xs.map (signedPermLetter σ ε)) := by
        rw [List.map_cons, mul_mk, List.singleton_append]
      rw [hcons1, _root_.map_mul, hcons2, signedPermAut_mk_map σ ε xs]; congr 1
      rcases s with ⟨i, _ | _⟩ <;> cases hε : ε i <;> simp [mk_singleton_eq, signedPermAut_of, hε]

/-- Conjugation equivariance of `FreeGroup.whiteheadAut` under `FreeGroup.signedPermAut`: pushing
`signedPermAut σ ε` past `whiteheadAut A a` transports $(A, a)$ by `signedPermLetter σ ε`. -/
theorem signedPermAut_trans_whiteheadAut {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    (signedPermAut σ ε).trans
        (whiteheadAut (A.map (signedPermLetter σ ε).toEmbedding) (signedPermLetter σ ε a)) =
      (whiteheadAut A a).trans (signedPermAut σ ε) :=
  mulAut_ext_of fun i ↦ by
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, signedPermAut_of, whiteheadAut_of,
      whiteheadGenImg_def]
    by_cases hi : i = a.1
    · subst hi; cases hε : ε a.1 <;>
        simp [mk_singleton_eq, whiteheadAut_of, whiteheadGenImg_def, signedPermAut_of, hε]
    · have hσi : σ i ≠ σ a.1 := fun h ↦ hi (σ.injective h)
      have hτ_a : signedPermAut σ ε (mk [a]) = mk [signedPermLetter σ ε a] := by
        simpa using signedPermAut_mk_map σ ε [a]
      have hmem (b : Bool) : (σ i, b) ∈ A.map (signedPermLetter σ ε).toEmbedding ↔
          (i, b == ε i) ∈ A := by
        rw [← (signedPermLetter σ ε).apply_symm_apply (σ i, b), Finset.mem_map_equiv]; simp
      simp only [hi, ↓reduceIte, mk_singleton_beq_true, _root_.map_mul, signedPermAut_of]
      cases hεi : ε i
      · have hmk_f : mk [(σ i, false)] = (of (σ i))⁻¹ := rfl
        rw [hmk_f, _root_.map_inv, whiteheadAut_of, whiteheadGenImg_def]
        simp only [signedPermLetter_apply, beq_true, hσi, ↓reduceIte, hmem, hεi, beq_false,
          Bool.not_true, Bool.not_false]
        by_cases ht : (i, true) ∈ A <;> by_cases hf : (i, false) ∈ A
        · simp only [ht, hf, ↓reduceIte, _root_.map_inv, hτ_a, signedPermLetter_apply]; group
        · simp only [ht, hf, ↓reduceIte, _root_.map_one, hτ_a, signedPermLetter_apply]; group
        · simp only [ht, hf, ↓reduceIte, _root_.map_one, _root_.map_inv, hτ_a,
            signedPermLetter_apply]; group
        · simp only [ht, hf, ↓reduceIte, _root_.map_one]; group
      · have hmk_t : mk [(σ i, true)] = of (σ i) := rfl
        rw [hmk_t, whiteheadAut_of, whiteheadGenImg_def]
        simp only [signedPermLetter_apply, beq_true, hσi, ↓reduceIte, hmem, hεi]
        by_cases ht : (i, true) ∈ A <;> by_cases hf : (i, false) ∈ A <;>
          simp only [ht, hf, ↓reduceIte, _root_.map_one, _root_.map_inv, hτ_a,
            signedPermLetter_apply]

private lemma isReduced_map_signedPermLetter {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    ∀ {w : List (Fin g × Bool)}, IsReduced w → IsReduced (w.map (signedPermLetter σ ε))
  | [], _ => IsReduced.nil
  | [_], _ => IsReduced.singleton
  | s₁ :: s₂ :: xs, hred => by
      rw [isReduced_cons_cons_iff] at hred; simp only [List.map_cons, isReduced_cons_cons_iff]
      refine ⟨fun h ↦ hred.1 ?_, isReduced_map_signedPermLetter σ ε hred.2⟩
      rw [← signedPermLetter_bar] at h; exact (signedPermLetter σ ε).injective h

private lemma isCyclicallyReduced_map_signedPermLetter {g : ℕ} (σ : Equiv.Perm (Fin g))
    (ε : Fin g → Bool) {w : List (Fin g × Bool)} (hw : IsCyclicallyReduced w) :
    IsCyclicallyReduced (w.map (signedPermLetter σ ε)) := by
  rw [isCyclicallyReduced_iff_head_getLast] at hw ⊢
  refine ⟨isReduced_map_signedPermLetter σ ε hw.1, fun a b ha hb hab ↦ ?_⟩
  rw [List.head?_map] at ha; rw [List.getLast?_map] at hb
  rcases h1 : w.head? with _ | s₁ <;> rw [h1] at ha
  · simp at ha
  · rcases h2 : w.getLast? with _ | s₂ <;> rw [h2] at hb
    · simp at hb
    · simp only [Option.map_some, Option.some.injEq] at ha hb
      subst ha hb; rw [← signedPermLetter_bar] at hab
      exact hw.2 s₁ s₂ h1 h2 ((signedPermLetter σ ε).injective hab)

/-- Signed-permutation automorphisms preserve the cyclically reduced word norm
`FreeGroup.cyclicNorm`. -/
@[simp, grind =] theorem cyclicNorm_signedPermAut {g : ℕ} (σ : Equiv.Perm (Fin g))
    (ε : Fin g → Bool) (x : FreeGroup (Fin g)) :
    (signedPermAut σ ε x).cyclicNorm = x.cyclicNorm := by
  obtain ⟨w, u, hw, hlen, hux⟩ := exists_isCyclicallyReduced_conj x
  have hconj : signedPermAut σ ε u * signedPermAut σ ε x * (signedPermAut σ ε u)⁻¹ =
      mk (w.map (signedPermLetter σ ε)) := by
    rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, hux, signedPermAut_mk_map]
  rw [← cyclicNorm_conj (signedPermAut σ ε u), hconj,
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_map_signedPermLetter σ ε hw),
    List.length_map, hlen]

/-- Post-composing $\Phi \in \mathrm{Aut}(F_g)$ with any signed-permutation automorphism
`FreeGroup.signedPermAut σ ε` preserves `FreeGroup.roseNorm`. -/
@[simp, grind =] theorem roseNorm_trans_signedPermAut {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    roseNorm (Φ.trans (signedPermAut σ ε)) = roseNorm Φ := by
  simp only [roseNorm_def, MulEquiv.trans_apply, cyclicNorm_signedPermAut]

/-- Post-composing $\Phi \in \mathrm{Aut}(F_g)$ with a complementary Whitehead cut
`(Aᶜ, SignedGen.bar a)` yields the same `FreeGroup.roseNorm` as post-composing with `(A, a)`. -/
@[simp, grind =] theorem roseNorm_trans_whiteheadAut_compl {g : ℕ}
    (Φ : MulAut (FreeGroup (Fin g))) (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    roseNorm (Φ.trans (whiteheadAut (Aᶜ) (SignedGen.bar a))) =
      roseNorm (Φ.trans (whiteheadAut A a)) := by
  have hassoc : Φ.trans ((whiteheadAut A a).trans (MulAut.conj (mk [a])⁻¹)) =
      (Φ.trans (whiteheadAut A a)).trans (MulAut.conj (mk [a])⁻¹) := rfl
  rw [whiteheadAut_compl_eq_trans_conj, hassoc, roseNorm_trans_conj]

/-- Automatic geometricity of norm-changing Whitehead cuts: if $(D, d)$ is a Whitehead cut
satisfying `roseNorm (Φ.trans (whiteheadAut D d)) ≠ roseNorm Φ`, then $(D, d)$ is geometric
($2 \le |D| \le 2g - 2$). -/
theorem IsWhiteheadCut.isGeometric_of_roseNorm_ne {g : ℕ} {D : Finset (Fin g × Bool)}
    {d : Fin g × Bool} (hd : IsWhiteheadCut D d) {Φ : MulAut (FreeGroup (Fin g))}
    (hne : roseNorm (Φ.trans (whiteheadAut D d)) ≠ roseNorm Φ) : IsGeometricWhiteheadCut D d := by
  obtain ⟨hd_in, hd_out⟩ := (isWhiteheadCut_iff D d).mp hd
  rw [isGeometricWhiteheadCut_iff]; refine ⟨hd, ?_, ?_⟩
  · have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨d, hd_in⟩
    by_contra hlt
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
    have hdx : d = x := Finset.mem_singleton.mp (hx ▸ hd_in); subst hdx
    rw [hx, whiteheadAut_singleton] at hne; exact hne rfl
  · have hc_compl := Finset.card_compl D; have hu := card_fin_prod_bool g
    have hpos_c : 1 ≤ (Dᶜ).card :=
      Finset.card_pos.mpr ⟨SignedGen.bar d, Finset.mem_compl.mpr hd_out⟩
    by_contra hgt
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (Dᶜ).card = 1)
    have hdy : SignedGen.bar d = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_compl.mpr hd_out)
    subst hdy
    have hcompl_eq := roseNorm_trans_whiteheadAut_compl Φ D d
    rw [hy, whiteheadAut_singleton] at hcompl_eq; exact hne hcompl_eq.symm

/-- Active nontrivial witness on `FreeGroup (Fin 2)` for
`FreeGroup.IsWhiteheadCut.isGeometric_of_roseNorm_ne` alongside a non-norm-changing non-geometric
Whitehead cut. -/
theorem exists_roseNorm_ne_and_eq_whiteheadCut_fin_two :
    (∃ (D : Finset (Fin 2 × Bool)) (d : Fin 2 × Bool) (Φ : MulAut (FreeGroup (Fin 2))),
      IsWhiteheadCut D d ∧ roseNorm (Φ.trans (whiteheadAut D d)) ≠ roseNorm Φ ∧
        IsGeometricWhiteheadCut D d) ∧
    (∃ (D : Finset (Fin 2 × Bool)) (d : Fin 2 × Bool) (Φ : MulAut (FreeGroup (Fin 2))),
      IsWhiteheadCut D d ∧ roseNorm (Φ.trans (whiteheadAut D d)) = roseNorm Φ ∧
        ¬ IsGeometricWhiteheadCut D d) := by
  refine ⟨⟨{(1, false), (0, false)}, (1, false), MulEquiv.refl (FreeGroup (Fin 2)), ?_⟩,
    ⟨{(0, true)}, (0, true), MulEquiv.refl (FreeGroup (Fin 2)), ?_⟩⟩
  · have hcut : IsWhiteheadCut ({(1, false), (0, false)} : Finset (Fin 2 × Bool)) (1, false) := by
      decide
    have hne : roseNorm ((MulEquiv.refl (FreeGroup (Fin 2))).trans
          (whiteheadAut {(1, false), (0, false)} (1, false))) ≠
        roseNorm (MulEquiv.refl (FreeGroup (Fin 2))) := by
      change roseNorm (whiteheadAut {(1, false), (0, false)} (1, false)) ≠
        roseNorm (MulEquiv.refl (FreeGroup (Fin 2)))
      rw [whiteheadAut_pair_false_eq_nielsenMul (by decide : (0 : Fin 2) ≠ 1)]
      exact ne_of_gt roseNorm_refl_lt_nielsenMul_fin_two
    exact ⟨hcut, hne, hcut.isGeometric_of_roseNorm_ne hne⟩
  · refine ⟨by decide, ?_, by decide⟩
    rw [whiteheadAut_singleton]; rfl

end SignedPermEquivarianceAndNorm

end FreeGroup
