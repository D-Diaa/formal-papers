module

public import PaperLib.Algebra.Group.AbstractFactorization.Defs

/-!
# Free-Monoid Factorizations, Word Preorder, and Minimal Factorizations

This module develops free-monoid factorizations in arbitrary monoids:
`PaperLib.Monoid.factorizationHom`, `PaperLib.Monoid.freeWordLength`,
`PaperLib.Monoid.IsSquareFreeWord`, `PaperLib.Monoid.IsFreeWordOver`,
`PaperLib.Monoid.WordLE`, `PaperLib.Monoid.WordEquiv`, `PaperLib.Monoid.WordLT`,
$S$-factorizations and minimal $S$-factorizations, classical and minimal factorization classes
(`PaperLib.Monoid.IsFactorableIn` .. `PaperLib.Monoid.IsUmFIn`) with irreducible and atomic
specializations, minimal factorization existence, hierarchy implications, acyclicity of
Dedekind-finite BF monoids, divisor-closed inheritance, and `MulEquiv`/`MulOpposite` invariance.

## Main definitions

- `PaperLib.Monoid.factorizationHom`, `PaperLib.Monoid.freeWordLength`,
  `PaperLib.Monoid.IsSquareFreeWord`, `PaperLib.Monoid.IsFreeWordOver`: canonical factorization
  homomorphism, word length, square-free words, and words over a subset $S \subseteq M$.
- `PaperLib.Monoid.WordLE`, `PaperLib.Monoid.WordEquiv`, `PaperLib.Monoid.WordLT`,
  `PaperLib.Monoid.wordEquivSetoid`: word preorder, equivalence, strict order, and setoid.
- `PaperLib.Monoid.IsFactorizationIn`, `PaperLib.Monoid.IsMinFactorizationIn`: $S$-factorizations
  and minimal $S$-factorizations.
- `PaperLib.Monoid.IsFactorableIn` .. `PaperLib.Monoid.IsUmFIn`,
  `PaperLib.Monoid.IsFactorable` .. `PaperLib.Monoid.IsUmF`,
  `PaperLib.Monoid.IsAtomicDiv` .. `PaperLib.Monoid.IsUmFAtomic`: classical and minimal
  factorization classes relative to $S$, divisibility-irreducibles, and divisibility-atoms.

## Main results

- `PaperLib.Monoid.twoSidedDvd_factorizationHom_of_mem`,
  `PaperLib.Monoid.wordLE_iff_exists_perm_sublist`, `PaperLib.Monoid.WordLT.length_lt`,
  `PaperLib.Monoid.wordLT_wf`, `PaperLib.Monoid.wordEquiv_iff_perm_of_associated_eq`: word
  divisibility, sublist-permutation characterization, well-foundedness of `WordLT`, and permutation
  equivalence.
- `PaperLib.Monoid.exists_isMinFactorizationIn_le`,
  `PaperLib.Monoid.IsFactorableIn.exists_isMinFactorizationIn`,
  `PaperLib.Monoid.isFactorizationIn_one_iff`,
  `PaperLib.Monoid.isMinFactorizationIn_irreducible_iff_of_quark`,
  `PaperLib.Monoid.IsUFIn.isFFIn` .. `PaperLib.Monoid.IsFFIn.isFmFIn`,
  `PaperLib.Monoid.isAcyclic_of_isBF_of_isDedekindFinite`: existence and uniqueness of minimal
  factorizations, factorization-class hierarchy, and acyclicity of Dedekind-finite BF monoids.
- `PaperLib.Monoid.IsDivisorClosed.isFactorable` .. `PaperLib.Monoid.IsDivisorClosed.isUmF`,
  `PaperLib.Monoid.isFactorable_congr` .. `PaperLib.Monoid.isUmFAtomic_congr`,
  `PaperLib.Monoid.isFactorable_op_iff` .. `PaperLib.Monoid.isUmFAtomic_op_iff`: divisor-closed
  submonoid inheritance, `MulEquiv` invariance, and `MulOpposite` invariance.

## References

* [A. Geroldinger and F. Halter-Koch, *Non-Unique Factorizations*][geroldinger_halterkoch_2006]
  (2006), Chapman & Hall/CRC, doi:10.1201/9781420003208.
* [A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*][clifford_preston_1964]
  (1964), American Mathematical Society.
* [D. D. Anderson, D. F. Anderson, and M. Zafrullah, *Factorization in integral
  domains*][anderson_anderson_zafrullah_1990] (1990), J. Pure Appl. Algebra 69, 1–19,
  doi:10.1016/0022-4049(90)90074-r.
* [S. Tringali, *An abstract factorization theorem and some applications*][tringali_2022] (2022),
  Journal of Algebra 602, 352–380, doi:10.1016/j.jalgebra.2022.03.023.
-/

public section

namespace PaperLib

namespace Monoid
/-! ### 1. Factorization Homomorphism and Word Attributes -/
section WordBasics

/-- Canonical factorization homomorphism `FreeMonoid M →* M` multiplying letters in $M$. -/
def factorizationHom (M : Type*) [Monoid M] : FreeMonoid M →* M := FreeMonoid.lift id

lemma factorizationHom_def (M : Type*) [Monoid M] :
    factorizationHom M = FreeMonoid.lift id := by rfl

@[simp, grind =] theorem factorizationHom_of {M : Type*} [Monoid M] (x : M) :
    factorizationHom M (FreeMonoid.of x) = x := by rfl

theorem factorizationHom_ofList {M : Type*} [Monoid M] (l : List M) :
    factorizationHom M (FreeMonoid.ofList l) = l.prod := by simp [factorizationHom_def]

theorem factorizationHom_toList {M : Type*} [Monoid M] (w : FreeMonoid M) :
    (FreeMonoid.toList w).prod = factorizationHom M w := by
  simpa using (factorizationHom_ofList (FreeMonoid.toList w)).symm

/-- Every letter in $w$ two-sided divides `Monoid.factorizationHom M w`. -/
theorem twoSidedDvd_factorizationHom_of_mem {M : Type*} [Monoid M] {w : FreeMonoid M} {x : M}
    (hx : x ∈ FreeMonoid.toList w) : TwoSidedDvd x (factorizationHom M w) := by
  have aux : ∀ l : List M, x ∈ l → TwoSidedDvd x l.prod := fun l hl ↦ by
    induction l with
    | nil => simp at hl
    | cons y ys ih =>
      rcases List.mem_cons.mp hl with rfl | hy
      · exact twoSidedDvd_mul_right x ys.prod
      · exact (ih hy).trans (twoSidedDvd_mul_left y ys.prod)
  rw [← factorizationHom_toList]; exact aux (FreeMonoid.toList w) hx

/-- Number of letters in a word $w \in \mathrm{FreeMonoid}\, M$. -/
def freeWordLength {M : Type*} (w : FreeMonoid M) : ℕ := (FreeMonoid.toList w).length

lemma freeWordLength_def {M : Type*} (w : FreeMonoid M) :
    freeWordLength w = w.toList.length := by rfl

@[simp, grind =] theorem freeWordLength_one {M : Type*} :
    freeWordLength (1 : FreeMonoid M) = 0 := by rfl

@[simp, grind =] theorem freeWordLength_of {M : Type*} (x : M) :
    freeWordLength (FreeMonoid.of x) = 1 := by rfl

@[simp, grind =] theorem freeWordLength_mul {M : Type*} (a b : FreeMonoid M) :
    freeWordLength (a * b) = freeWordLength a + freeWordLength b := by simp [freeWordLength_def]

@[simp, grind =] theorem freeWordLength_ofList {M : Type*} (l : List M) :
    freeWordLength (FreeMonoid.ofList l) = l.length := by rfl

@[simp, grind =] theorem freeWordLength_eq_zero_iff {M : Type*} {w : FreeMonoid M} :
    freeWordLength w = 0 ↔ w = 1 := by simp [freeWordLength_def, FreeMonoid.ext_iff]

theorem freeWordLength_pow {M : Type*} (w : FreeMonoid M) (n : ℕ) :
    freeWordLength (w ^ n) = n * freeWordLength w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, freeWordLength_mul, ih, Nat.succ_mul]

theorem freeWordLength_map {M N : Type*} (f : M → N) (w : FreeMonoid M) :
    freeWordLength (FreeMonoid.map f w) = freeWordLength w := by simp [freeWordLength_def]

/-- A word in `FreeMonoid M` is *square-free* if its letter list has no duplicates. -/
def IsSquareFreeWord {M : Type*} (w : FreeMonoid M) : Prop := (FreeMonoid.toList w).Nodup

lemma isSquareFreeWord_def {M : Type*} (w : FreeMonoid M) :
    IsSquareFreeWord w = w.toList.Nodup := by rfl

@[simp, grind =] theorem isSquareFreeWord_iff {M : Type*} {w : FreeMonoid M} :
    IsSquareFreeWord w ↔ (FreeMonoid.toList w).Nodup := Iff.rfl

theorem isSquareFreeWord_one {M : Type*} : IsSquareFreeWord (1 : FreeMonoid M) := List.nodup_nil

theorem isSquareFreeWord_of {M : Type*} (x : M) : IsSquareFreeWord (FreeMonoid.of x) :=
  List.nodup_singleton x

theorem IsSquareFreeWord.of_sublist {M : Type*} {a b : FreeMonoid M}
    (hsub : (FreeMonoid.toList a).Sublist (FreeMonoid.toList b)) (hb : IsSquareFreeWord b) :
    IsSquareFreeWord a := List.Nodup.sublist hsub hb

theorem IsSquareFreeWord.of_perm {M : Type*} {a b : FreeMonoid M}
    (hperm : (FreeMonoid.toList a).Perm (FreeMonoid.toList b)) (hb : IsSquareFreeWord b) :
    IsSquareFreeWord a := (List.Perm.nodup_iff hperm).mpr hb

/-- Predicate stating that every letter of $w$ lies in $S \subseteq M$. -/
def IsFreeWordOver {M : Type*} (S : Set M) (w : FreeMonoid M) : Prop :=
  ∀ x ∈ FreeMonoid.toList w, x ∈ S

lemma isFreeWordOver_def {M : Type*} (S : Set M) (w : FreeMonoid M) :
    IsFreeWordOver S w = ∀ x ∈ FreeMonoid.toList w, x ∈ S := by rfl

@[grind =] theorem isFreeWordOver_iff {M : Type*} {S : Set M} {w : FreeMonoid M} :
    IsFreeWordOver S w ↔ ∀ x ∈ FreeMonoid.toList w, x ∈ S := Iff.rfl

theorem isFreeWordOver_one {M : Type*} (S : Set M) :
    IsFreeWordOver S (1 : FreeMonoid M) := by simp [isFreeWordOver_iff]

theorem isFreeWordOver_of {M : Type*} {S : Set M} {x : M} :
    IsFreeWordOver S (.of x) ↔ x ∈ S := by simp [isFreeWordOver_iff]

theorem isFreeWordOver_mul {M : Type*} {S : Set M} {a b : FreeMonoid M} :
    IsFreeWordOver S (a * b) ↔ IsFreeWordOver S a ∧ IsFreeWordOver S b := by
  simp [isFreeWordOver_iff, forall_and, or_imp]

theorem isFreeWordOver_pow {M : Type*} {S : Set M} {w : FreeMonoid M} (hw : IsFreeWordOver S w)
    (n : ℕ) : IsFreeWordOver S (w ^ n) := by
  induction n with
  | zero => exact isFreeWordOver_one S
  | succ n ih => exact isFreeWordOver_mul.mpr ⟨ih, hw⟩

theorem IsFreeWordOver.mono {M : Type*} {S T : Set M} (hST : S ⊆ T) {w : FreeMonoid M}
    (hw : IsFreeWordOver S w) : IsFreeWordOver T w := fun _ hx ↦ hST (hw _ hx)

end WordBasics
/-! ### 2. Word Preorder, Equivalence, and Strict Order -/
section WordOrder
variable {M : Type*} [Monoid M]

/-- Word preorder $\sqsubseteq_M$ on `FreeMonoid M`: an index injection matching letters up to
`Monoid.TwoSidedAssociated`. -/
def WordLE (a b : FreeMonoid M) : Prop :=
  ∃ f : Fin (FreeMonoid.toList a).length ↪ Fin (FreeMonoid.toList b).length,
    ∀ i, TwoSidedAssociated ((FreeMonoid.toList a).get i) ((FreeMonoid.toList b).get (f i))

lemma wordLE_def (a b : FreeMonoid M) : WordLE a b =
    ∃ f : Fin (FreeMonoid.toList a).length ↪ Fin (FreeMonoid.toList b).length,
      ∀ i, TwoSidedAssociated ((FreeMonoid.toList a).get i) ((FreeMonoid.toList b).get (f i)) := by
  rfl

theorem wordLE_iff {a b : FreeMonoid M} : WordLE a b ↔
    ∃ f : Fin (FreeMonoid.toList a).length ↪ Fin (FreeMonoid.toList b).length,
      ∀ i, TwoSidedAssociated ((FreeMonoid.toList a).get i) ((FreeMonoid.toList b).get (f i)) :=
  Iff.rfl

/-- Word equivalence $\equiv_M$ induced by `Monoid.WordLE`. -/
def WordEquiv (a b : FreeMonoid M) : Prop := WordLE a b ∧ WordLE b a

lemma wordEquiv_def (a b : FreeMonoid M) :
    WordEquiv a b = (WordLE a b ∧ WordLE b a) := by rfl

@[simp, grind =] theorem wordEquiv_iff {a b : FreeMonoid M} :
    WordEquiv a b ↔ WordLE a b ∧ WordLE b a := Iff.rfl

/-- Strict word order $\sqsubset_M$ induced by `Monoid.WordLE`. -/
def WordLT (a b : FreeMonoid M) : Prop := WordLE a b ∧ ¬ WordLE b a

lemma wordLT_def (a b : FreeMonoid M) : WordLT a b = (WordLE a b ∧ ¬ WordLE b a) := by rfl

@[simp, grind =] theorem wordLT_iff {a b : FreeMonoid M} :
    WordLT a b ↔ WordLE a b ∧ ¬ WordLE b a := Iff.rfl

@[refl] theorem WordLE.refl (a : FreeMonoid M) : WordLE a a :=
  ⟨Function.Embedding.refl _, fun _ ↦ TwoSidedAssociated.refl _⟩

theorem WordLE.trans {a b c : FreeMonoid M} (hab : WordLE a b) (hbc : WordLE b c) : WordLE a c :=
  let ⟨f, hf⟩ := hab; let ⟨g, hg⟩ := hbc; ⟨f.trans g, fun i ↦ (hf i).trans (hg (f i))⟩

/-- `Monoid.WordLE` implies inequality of word lengths. -/
theorem WordLE.length_le {a b : FreeMonoid M} (h : WordLE a b) :
    freeWordLength a ≤ freeWordLength b := by
  obtain ⟨f, _⟩ := h; simpa [freeWordLength_def] using Fintype.card_le_of_embedding f

theorem wordLE_one (b : FreeMonoid M) : WordLE (1 : FreeMonoid M) b :=
  ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩

private lemma sublist_exists_emb {α : Type*} {s l : List α} (h : s.Sublist l) :
    ∃ g : Fin s.length ↪ Fin l.length, ∀ i, s.get i = l.get (g i) := by
  induction h with
  | slnil => exact ⟨.refl _, fun i ↦ i.elim0⟩
  | @cons _ l _ _ ih => obtain ⟨g, hg⟩ := ih
                        exact ⟨g.trans (Fin.succEmb l.length), fun i ↦ by simpa using hg i⟩
  | @cons_cons _ _ _ _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨⟨Fin.cases 0 (fun j ↦ (g j).succ), fun i₁ i₂ heq ↦ ?_⟩, Fin.cases rfl fun j ↦ hg j⟩
    cases i₁ using Fin.cases with
    | zero => cases i₂ using Fin.cases with
      | zero => rfl | succ _ => exact absurd (congrArg Fin.val heq) (by simp)
    | succ _ => cases i₂ using Fin.cases with
      | zero => exact absurd (congrArg Fin.val heq) (by simp)
      | succ _ => exact congrArg Fin.succ (g.injective (Fin.succ_inj.mp (by simpa using heq)))

private lemma perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (e i) := by
  induction h with
  | nil => exact ⟨.refl _, fun i ↦ i.elim0⟩
  | @cons _ _ _ _ ih => obtain ⟨e, he⟩ := ih; exact ⟨⟨Fin.cases 0 (fun j ↦ (e j).succ),
      Fin.cases 0 (fun j ↦ (e.symm j).succ), Fin.cases rfl (fun _ ↦ by simp),
      Fin.cases rfl (fun _ ↦ by simp)⟩, Fin.cases rfl (fun j ↦ by simpa using he j)⟩
  | swap _ _ l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, Fin.cases (by simp [Equiv.swap_apply_left])
      (Fin.cases (by simp [Equiv.swap_apply_right]) fun k ↦ ?_)⟩
    exact by
      have h1 : (k.succ.succ : Fin (l.length + 2)) ≠ 1 :=
        fun h ↦ by have hk := congrArg Fin.val h; simp at hk
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private lemma wordLE_list_aux (la : List M) :
    ∀ (lb : List M) (f : Fin la.length ↪ Fin lb.length),
      (∀ i, TwoSidedAssociated (la.get i) (lb.get (f i))) →
        ∃ l : List M, l.Perm lb ∧ ∃ s : List M, s.Sublist l ∧
          List.Forall₂ TwoSidedAssociated la s := by
  induction la with
  | nil => intro lb _ _; exact ⟨lb, List.Perm.refl _, [], List.nil_sublist _, List.Forall₂.nil⟩
  | cons x xs ih =>
    intro lb f hf
    let j : ℕ := (f 0).val; have hj : j < lb.length := (f 0).isLt
    have hb'_len : (lb.eraseIdx j).length = lb.length - 1 := List.length_eraseIdx_of_lt hj
    have hne : ∀ i : Fin xs.length, (f i.succ).val ≠ j :=
      fun i heq ↦ Fin.succ_ne_zero i (f.injective (Fin.ext heq))
    let gFun : Fin xs.length → Fin (lb.eraseIdx j).length := fun i ↦
      if h : (f i.succ).val < j then ⟨(f i.succ).val, by omega⟩
      else ⟨(f i.succ).val - 1, by have := (f i.succ).isLt; have := hne i; omega⟩
    have hgFun_inj : Function.Injective gFun := fun i₁ i₂ heq ↦ by
      have := hne i₁; have := hne i₂; rw [Fin.ext_iff] at heq; dsimp only [gFun] at heq
      split_ifs at heq with h₁ h₂ <;> simp only at heq
      · exact Fin.succ_inj.mp (f.injective (Fin.ext heq))
      · omega
      · omega
      · exact Fin.succ_inj.mp (f.injective (Fin.ext (by omega)))
    have hg_assoc : ∀ i : Fin xs.length,
        TwoSidedAssociated (xs.get i) ((lb.eraseIdx j).get (gFun i)) := fun i ↦ by
      have hne_i := hne i; have hget_b' : (lb.eraseIdx j).get (gFun i) = lb.get (f i.succ) := by
        simp only [List.get_eq_getElem]
        by_cases hlt : (f i.succ).val < j
        · have hval : (gFun i).val = (f i.succ).val := by simp [gFun, hlt]
          rw [List.getElem_eraseIdx_of_lt (gFun i).isLt (by omega)]; congr 1
        · have hval : (gFun i).val = (f i.succ).val - 1 := by simp [gFun, hlt]
          rw [List.getElem_eraseIdx_of_ge (gFun i).isLt (by omega)]; congr 1; omega
      rw [hget_b']; exact hf i.succ
    obtain ⟨l', hl', s', hs', hfa⟩ := ih (lb.eraseIdx j) ⟨gFun, hgFun_inj⟩ hg_assoc
    exact ⟨lb[j] :: l', (hl'.cons lb[j]).trans (List.getElem_cons_eraseIdx_perm hj),
      lb[j] :: s', hs'.cons_cons lb[j],
      List.Forall₂.cons (by simpa [List.get_eq_getElem, j] using hf 0) hfa⟩

/-- Characterization of `Monoid.WordLE` via sublists of permutations up to letterwise
`Monoid.TwoSidedAssociated`. -/
theorem wordLE_iff_exists_perm_sublist {a b : FreeMonoid M} : WordLE a b ↔
    ∃ l : List M, l.Perm (FreeMonoid.toList b) ∧
      ∃ s : List M, s.Sublist l ∧ List.Forall₂ TwoSidedAssociated (FreeMonoid.toList a) s := by
  constructor
  · rintro ⟨f, hf⟩; exact wordLE_list_aux (FreeMonoid.toList a) (FreeMonoid.toList b) f hf
  · rintro ⟨l, hl, s, hs, hfa⟩
    obtain ⟨g, hg⟩ := sublist_exists_emb hs; obtain ⟨e, he⟩ := perm_exists_equiv hl
    have hlen : (FreeMonoid.toList a).length = s.length := hfa.length_eq
    refine ⟨⟨fun i ↦ e (g (i.cast hlen)), fun i j hij ↦
      Fin.ext (by simpa using congrArg Fin.val (g.injective (e.injective hij)))⟩, fun i ↦ ?_⟩
    have hfa_i := (List.forall₂_iff_get.mp hfa).2 i.val i.isLt (hlen ▸ i.isLt)
    have hget : s.get (i.cast hlen) = (FreeMonoid.toList b).get (e (g (i.cast hlen))) :=
      (hg (i.cast hlen)).trans (he (g (i.cast hlen)))
    exact hget ▸ hfa_i

theorem wordLE_of_sublist_perm {a b : FreeMonoid M} {l : List M}
    (ha : (FreeMonoid.toList a).Sublist l) (hb : l.Perm (FreeMonoid.toList b)) : WordLE a b :=
  wordLE_iff_exists_perm_sublist.mpr
    ⟨l, hb, FreeMonoid.toList a, ha, List.forall₂_same.mpr fun _ _ ↦ TwoSidedAssociated.refl _⟩

theorem wordLE_of_perm {a b : FreeMonoid M}
    (h : (FreeMonoid.toList a).Perm (FreeMonoid.toList b)) : WordEquiv a b :=
  ⟨wordLE_of_sublist_perm (.refl _) h, wordLE_of_sublist_perm (.refl _) h.symm⟩

@[refl] theorem WordEquiv.refl (a : FreeMonoid M) : WordEquiv a a := ⟨WordLE.refl a, WordLE.refl a⟩

@[symm] theorem WordEquiv.symm {a b : FreeMonoid M} (h : WordEquiv a b) : WordEquiv b a :=
  ⟨h.2, h.1⟩

theorem WordEquiv.trans {a b c : FreeMonoid M} (hab : WordEquiv a b) (hbc : WordEquiv b c) :
    WordEquiv a c := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

theorem wordEquiv_equivalence : Equivalence (WordEquiv (M := M)) :=
  ⟨WordEquiv.refl, WordEquiv.symm, WordEquiv.trans⟩

variable (M) in
/-- Setoid on `FreeMonoid M` induced by `Monoid.WordEquiv`. -/
def wordEquivSetoid : Setoid (FreeMonoid M) := ⟨WordEquiv, wordEquiv_equivalence⟩

/-- Equivalent words have the same `Monoid.freeWordLength`. -/
theorem WordEquiv.length_eq {a b : FreeMonoid M} (h : WordEquiv a b) :
    freeWordLength a = freeWordLength b := Nat.le_antisymm h.1.length_le h.2.length_le

/-- Strictly `Monoid.WordLT`-smaller words have strictly smaller `Monoid.freeWordLength`. -/
theorem WordLT.length_lt {a b : FreeMonoid M} (h : WordLT a b) :
    freeWordLength a < freeWordLength b := by
  refine lt_of_le_of_ne h.1.length_le fun hlen ↦ ?_
  obtain ⟨f, hf⟩ := h.1
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simpa [freeWordLength_def] using hlen⟩)
  refine h.2 ⟨e.symm.toEmbedding, fun j ↦ ?_⟩
  have hej : f (e.symm j) = j := e.apply_symm_apply j; simpa [hej] using (hf (e.symm j)).symm

theorem WordLT.irrefl (a : FreeMonoid M) : ¬ WordLT a a := fun h ↦ h.2 h.1

theorem WordLT.asymm {a b : FreeMonoid M} (h : WordLT a b) : ¬ WordLT b a := fun h' ↦ h.2 h'.1

theorem WordLT.trans {a b c : FreeMonoid M} (hab : WordLT a b) (hbc : WordLT b c) : WordLT a c :=
  ⟨hab.1.trans hbc.1, fun hca ↦ hab.2 (hbc.1.trans hca)⟩

/-- `Monoid.WordLT` is well-founded on `FreeMonoid M`. -/
theorem wordLT_wf : WellFounded (WordLT (M := M)) :=
  Subrelation.wf (fun h ↦ WordLT.length_lt h) (InvImage.wf freeWordLength Nat.lt_wfRel.wf)

private lemma list_forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with | nil => exact h₂ | cons hr _ ih => exact List.Forall₂.cons hr ih

theorem WordLE.mul {a₁ a₂ b₁ b₂ : FreeMonoid M} (h₁ : WordLE a₁ b₁) (h₂ : WordLE a₂ b₂) :
    WordLE (a₁ * a₂) (b₁ * b₂) := by
  rw [wordLE_iff_exists_perm_sublist] at h₁ h₂ ⊢
  obtain ⟨l₁, hl₁, s₁, hs₁, hfa₁⟩ := h₁; obtain ⟨l₂, hl₂, s₂, hs₂, hfa₂⟩ := h₂
  exact ⟨l₁ ++ l₂, by simpa using hl₁.append hl₂, s₁ ++ s₂, hs₁.append hs₂, by
    simpa using list_forall₂_append hfa₁ hfa₂⟩

theorem WordLE.mul_left (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordLE a b) :
    WordLE (c * a) (c * b) := (WordLE.refl c).mul h

theorem WordLE.mul_right (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordLE a b) :
    WordLE (a * c) (b * c) := h.mul (WordLE.refl c)

theorem WordEquiv.mul {a₁ a₂ b₁ b₂ : FreeMonoid M} (h₁ : WordEquiv a₁ b₁) (h₂ : WordEquiv a₂ b₂) :
    WordEquiv (a₁ * a₂) (b₁ * b₂) := ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

theorem WordEquiv.mul_left (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordEquiv a b) :
    WordEquiv (c * a) (c * b) := (WordEquiv.refl c).mul h

theorem WordEquiv.mul_right (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordEquiv a b) :
    WordEquiv (a * c) (b * c) := h.mul (WordEquiv.refl c)

theorem WordLT.mul_left (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordLT a b) :
    WordLT (c * a) (c * b) := ⟨h.1.mul_left c, fun hba ↦ Nat.not_lt.mpr hba.length_le (by
  simpa [freeWordLength_mul] using Nat.add_lt_add_left h.length_lt (freeWordLength c))⟩

theorem WordLT.mul_right (c : FreeMonoid M) {a b : FreeMonoid M} (h : WordLT a b) :
    WordLT (a * c) (b * c) := ⟨h.1.mul_right c, fun hba ↦ Nat.not_lt.mpr hba.length_le (by
  simpa [freeWordLength_mul] using Nat.add_lt_add_right h.length_lt (freeWordLength c))⟩

theorem wordLT_of_sublist_length_lt {l₁ l₂ : List M} (hsub : l₁.Sublist l₂)
    (hlt : l₁.length < l₂.length) : WordLT (FreeMonoid.ofList l₁) (FreeMonoid.ofList l₂) :=
  ⟨wordLE_of_sublist_perm (by simpa using hsub) (List.Perm.refl _), fun hba ↦
    Nat.not_lt.mpr hba.length_le (by simpa [freeWordLength_ofList] using hlt)⟩

section AssociatedEq
variable (hassoc : ∀ x y : M, TwoSidedAssociated x y → x = y)
include hassoc

theorem wordLE_iff_exists_perm_sublist_of_associated_eq {a b : FreeMonoid M} : WordLE a b ↔
    ∃ l : List M, (FreeMonoid.toList a).Sublist l ∧ l.Perm (FreeMonoid.toList b) := by
  rw [wordLE_iff_exists_perm_sublist]
  refine ⟨fun ⟨l, hl, s, hs, hfa⟩ ↦ ?_, fun ⟨l, hsub, hl⟩ ↦
    ⟨l, hl, FreeMonoid.toList a, hsub, List.forall₂_same.mpr fun _ _ ↦ TwoSidedAssociated.refl _⟩⟩
  have heq : FreeMonoid.toList a = s :=
    (congrFun (congrFun List.forall₂_eq_eq_eq (FreeMonoid.toList a)) s).mp
      (hfa.imp fun {_ _} ↦ hassoc _ _)
  exact ⟨l, heq ▸ hs, hl⟩

/-- When `Monoid.TwoSidedAssociated` coincides with equality, `Monoid.WordEquiv a b` iff
`FreeMonoid.toList a` is a permutation of `FreeMonoid.toList b`. -/
theorem wordEquiv_iff_perm_of_associated_eq {a b : FreeMonoid M} :
    WordEquiv a b ↔ (FreeMonoid.toList a).Perm (FreeMonoid.toList b) := by
  refine ⟨fun ⟨hab, hba⟩ ↦ ?_, wordLE_of_perm⟩
  obtain ⟨l, hsub, hperm⟩ := (wordLE_iff_exists_perm_sublist_of_associated_eq hassoc).mp hab
  have hlen : (FreeMonoid.toList a).length = l.length := by
    have h1 := hab.length_le; have h2 := hba.length_le; have h3 := hperm.length_eq
    simp only [freeWordLength_def] at h1 h2; omega
  exact (hsub.eq_of_length hlen) ▸ hperm

theorem wordLT_iff_strict_sublist_perm_of_associated_eq {a b : FreeMonoid M} : WordLT a b ↔
    (∃ l : List M, (FreeMonoid.toList a).Sublist l ∧ l.Perm (FreeMonoid.toList b)) ∧
      freeWordLength a < freeWordLength b :=
  ⟨fun h ↦ ⟨(wordLE_iff_exists_perm_sublist_of_associated_eq hassoc).mp h.1, h.length_lt⟩,
   fun ⟨hex, hlt⟩ ↦ ⟨(wordLE_iff_exists_perm_sublist_of_associated_eq hassoc).mpr hex,
    fun hba ↦ Nat.not_lt.mpr hba.length_le hlt⟩⟩

theorem WordLE.exists_sublist_of_associated_eq {a b : FreeMonoid M} (hab : WordLE a b) :
    ∃ l : List M, l.Perm (FreeMonoid.toList a) ∧ l.Sublist (FreeMonoid.toList b) := by
  obtain ⟨l, hsub, hperm⟩ := (wordLE_iff_exists_perm_sublist_of_associated_eq hassoc).mp hab
  exact List.subperm_iff.mpr ⟨l, hperm, hsub⟩

theorem WordLE.isSquareFreeWord_of_associated_eq {a b : FreeMonoid M} (hab : WordLE a b)
    (hb : IsSquareFreeWord b) : IsSquareFreeWord a := by
  obtain ⟨l, hperm, hsub⟩ := hab.exists_sublist_of_associated_eq hassoc
  exact (List.Perm.nodup_iff hperm).mp (List.Nodup.sublist hsub hb)
end AssociatedEq
end WordOrder
/-! ### 3. Factorizations, Minimal Factorizations, and Factorization Classes -/
section FactorizationDefs
variable {M : Type*} [Monoid M]

/-- An $S$-factorization of $x \in M$ is a word over $S$ evaluating to $x$. -/
def IsFactorizationIn (S : Set M) (x : M) (w : FreeMonoid M) : Prop :=
  IsFreeWordOver S w ∧ factorizationHom M w = x

lemma isFactorizationIn_def (S : Set M) (x : M) (w : FreeMonoid M) :
    IsFactorizationIn S x w = (IsFreeWordOver S w ∧ factorizationHom M w = x) := by rfl

@[simp, grind =] theorem isFactorizationIn_iff {S : Set M} {x : M} {w : FreeMonoid M} :
    IsFactorizationIn S x w ↔ IsFreeWordOver S w ∧ factorizationHom M w = x := Iff.rfl

theorem IsFactorizationIn.mono {S T : Set M} (hST : S ⊆ T) {x : M} {w : FreeMonoid M}
    (hw : IsFactorizationIn S x w) : IsFactorizationIn T x w := ⟨hw.1.mono hST, hw.2⟩

theorem IsFactorizationIn.mul {S : Set M} {x y : M} {u v : FreeMonoid M}
    (hu : IsFactorizationIn S x u) (hv : IsFactorizationIn S y v) :
    IsFactorizationIn S (x * y) (u * v) :=
  ⟨isFreeWordOver_mul.mpr ⟨hu.1, hv.1⟩, by rw [map_mul, hu.2, hv.2]⟩

theorem IsFactorizationIn.pow {S : Set M} {x : M} {w : FreeMonoid M}
    (hw : IsFactorizationIn S x w) (n : ℕ) : IsFactorizationIn S (x ^ n) (w ^ n) :=
  ⟨isFreeWordOver_pow hw.1 n, by rw [map_pow, hw.2]⟩

/-- A minimal $S$-factorization of $x \in M$ is one minimal with respect to `Monoid.WordLT`. -/
def IsMinFactorizationIn (S : Set M) (x : M) (w : FreeMonoid M) : Prop :=
  IsFactorizationIn S x w ∧ ∀ w' : FreeMonoid M, IsFactorizationIn S x w' → ¬ WordLT w' w

lemma isMinFactorizationIn_def (S : Set M) (x : M) (w : FreeMonoid M) : IsMinFactorizationIn S x w =
    (IsFactorizationIn S x w ∧ ∀ w' : FreeMonoid M, IsFactorizationIn S x w' → ¬ WordLT w' w) := by
  rfl

@[grind =] theorem isMinFactorizationIn_iff {S : Set M} {x : M} {w : FreeMonoid M} :
    IsMinFactorizationIn S x w ↔ IsFactorizationIn S x w ∧
      ∀ w' : FreeMonoid M, IsFactorizationIn S x w' → ¬ WordLT w' w := Iff.rfl

/-- $M$ is *$S$-factorable* if every non-unit-divisor admits an $S$-factorization. -/
def IsFactorableIn (S : Set M) : Prop := ∀ x : M, ¬ IsUnitDivisor x → ∃ w, IsFactorizationIn S x w

lemma isFactorableIn_def (S : Set M) :
    IsFactorableIn S = ∀ x : M, ¬ IsUnitDivisor x → ∃ w, IsFactorizationIn S x w := by rfl

@[grind =] theorem isFactorableIn_iff {S : Set M} :
    IsFactorableIn S ↔ ∀ x : M, ¬ IsUnitDivisor x → ∃ w, IsFactorizationIn S x w := Iff.rfl

/-- $M$ is *$S$-BF* if $S$-factorable with bounded $S$-factorization lengths. -/
def IsBFIn (S : Set M) : Prop :=
  IsFactorableIn S ∧ ∀ x : M, BddAbove {n : ℕ | ∃ w, IsFactorizationIn S x w ∧ freeWordLength w = n}

lemma isBFIn_def (S : Set M) : IsBFIn S = (IsFactorableIn S ∧
    ∀ x : M, BddAbove {n : ℕ | ∃ w, IsFactorizationIn S x w ∧ freeWordLength w = n}) := by rfl

@[grind =] theorem isBFIn_iff {S : Set M} : IsBFIn S ↔ IsFactorableIn S ∧
    ∀ x : M, BddAbove {n : ℕ | ∃ w, IsFactorizationIn S x w ∧ freeWordLength w = n} := Iff.rfl

/-- $M$ is *$S$-HF* if $S$-factorable and $S$-factorizations have equal length. -/
def IsHFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ → freeWordLength w₁ = freeWordLength w₂

lemma isHFIn_def (S : Set M) : IsHFIn S = (IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ →
      freeWordLength w₁ = freeWordLength w₂) := by rfl

@[grind =] theorem isHFIn_iff {S : Set M} : IsHFIn S ↔ IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ →
      freeWordLength w₁ = freeWordLength w₂ := Iff.rfl

/-- $M$ is *$S$-FF* if $S$-factorable with finite `WordEquiv`-classes of factorizations. -/
def IsFFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ({q : Quotient (wordEquivSetoid M) |
    ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ IsFactorizationIn S x w}).Finite

lemma isFFIn_def (S : Set M) : IsFFIn S = (IsFactorableIn S ∧ ∀ x : M, ({q : Quotient
    (wordEquivSetoid M) | ∃ w, Quotient.mk _ w = q ∧ IsFactorizationIn S x w}).Finite) := by rfl

@[grind =] theorem isFFIn_iff {S : Set M} : IsFFIn S ↔ IsFactorableIn S ∧ ∀ x : M,
    ({q : Quotient (wordEquivSetoid M) |
      ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ IsFactorizationIn S x w}).Finite := Iff.rfl

/-- $M$ is *$S$-UF* if $S$-factorable with unique $S$-factorizations up to `WordEquiv`. -/
def IsUFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ → WordEquiv w₁ w₂

lemma isUFIn_def (S : Set M) : IsUFIn S = (IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ → WordEquiv w₁ w₂) := by rfl

@[grind =] theorem isUFIn_iff {S : Set M} : IsUFIn S ↔ IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsFactorizationIn S x w₁ → IsFactorizationIn S x w₂ → WordEquiv w₁ w₂ := Iff.rfl

/-- $M$ is *$S$-BmF* if $S$-factorable with bounded minimal $S$-factorization lengths. -/
def IsBmFIn (S : Set M) : Prop := IsFactorableIn S ∧
    ∀ x : M, BddAbove {n : ℕ | ∃ w, IsMinFactorizationIn S x w ∧ freeWordLength w = n}

lemma isBmFIn_def (S : Set M) : IsBmFIn S = (IsFactorableIn S ∧
    ∀ x : M, BddAbove {n : ℕ | ∃ w, IsMinFactorizationIn S x w ∧ freeWordLength w = n}) := by rfl

@[grind =] theorem isBmFIn_iff {S : Set M} : IsBmFIn S ↔ IsFactorableIn S ∧
    ∀ x : M, BddAbove {n : ℕ | ∃ w, IsMinFactorizationIn S x w ∧ freeWordLength w = n} := Iff.rfl

/-- $M$ is *$S$-HmF* if $S$-factorable and minimal $S$-factorizations have equal length. -/
def IsHmFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ →
      freeWordLength w₁ = freeWordLength w₂

lemma isHmFIn_def (S : Set M) : IsHmFIn S = (IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ →
      freeWordLength w₁ = freeWordLength w₂) := by rfl

@[grind =] theorem isHmFIn_iff {S : Set M} : IsHmFIn S ↔ IsFactorableIn S ∧ ∀ x : M,
    ∀ w₁ w₂, IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ →
      freeWordLength w₁ = freeWordLength w₂ := Iff.rfl

/-- $M$ is *$S$-FmF* if $S$-factorable with finite `WordEquiv`-classes of minimal words. -/
def IsFmFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ({q : Quotient (wordEquivSetoid M) |
    ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ IsMinFactorizationIn S x w}).Finite

lemma isFmFIn_def (S : Set M) : IsFmFIn S = (IsFactorableIn S ∧ ∀ x : M, ({q : Quotient
    (wordEquivSetoid M) | ∃ w, Quotient.mk _ w = q ∧ IsMinFactorizationIn S x w}).Finite) := by
  rfl

@[grind =] theorem isFmFIn_iff {S : Set M} : IsFmFIn S ↔ IsFactorableIn S ∧ ∀ x : M,
    ({q : Quotient (wordEquivSetoid M) |
      ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ IsMinFactorizationIn S x w}).Finite := Iff.rfl

/-- $M$ is *$S$-UmF* if $S$-factorable with unique minimal factorizations up to `WordEquiv`. -/
def IsUmFIn (S : Set M) : Prop := IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ → WordEquiv w₁ w₂

lemma isUmFIn_def (S : Set M) : IsUmFIn S = (IsFactorableIn S ∧ ∀ x : M, ∀ w₁ w₂,
    IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ → WordEquiv w₁ w₂) := by rfl

@[grind =] theorem isUmFIn_iff {S : Set M} : IsUmFIn S ↔ IsFactorableIn S ∧ ∀ x : M,
    ∀ w₁ w₂, IsMinFactorizationIn S x w₁ → IsMinFactorizationIn S x w₂ → WordEquiv w₁ w₂ :=
  Iff.rfl

end FactorizationDefs

section NamedClasses

variable (M : Type*) [Monoid M]

/-- $M$ is *factorable* if every non-unit-divisor factors into irreducibles. -/
def IsFactorable : Prop := IsFactorableIn (irreducibleDivSet M)

/-- $M$ is *BF* (bounded factorization) into divisibility-irreducibles. -/
def IsBF : Prop := IsBFIn (irreducibleDivSet M)

/-- $M$ is *HF* (half-factorial) into divisibility-irreducibles. -/
def IsHF : Prop := IsHFIn (irreducibleDivSet M)

/-- $M$ is *FF* (finite factorization) into divisibility-irreducibles. -/
def IsFF : Prop := IsFFIn (irreducibleDivSet M)

/-- $M$ is *UF* (unique factorization) into divisibility-irreducibles. -/
def IsUF : Prop := IsUFIn (irreducibleDivSet M)

/-- $M$ is *BmF* (bounded minimal factorization) into divisibility-irreducibles. -/
def IsBmF : Prop := IsBmFIn (irreducibleDivSet M)

/-- $M$ is *HmF* (half-minimal-factorial) into divisibility-irreducibles. -/
def IsHmF : Prop := IsHmFIn (irreducibleDivSet M)

/-- $M$ is *FmF* (finite minimal factorization) into divisibility-irreducibles. -/
def IsFmF : Prop := IsFmFIn (irreducibleDivSet M)

/-- $M$ is *UmF* (unique minimal factorization) into divisibility-irreducibles. -/
def IsUmF : Prop := IsUmFIn (irreducibleDivSet M)

/-- $M$ is *divisibility-atomic* if every non-unit-divisor factors into atoms. -/
def IsAtomicDiv : Prop := IsFactorableIn (atomDivSet M)

/-- $M$ is *BF-atomic* (bounded factorization into atoms). -/
def IsBFAtomic : Prop := IsBFIn (atomDivSet M)

/-- $M$ is *HF-atomic* (half-factorial into atoms). -/
def IsHFAtomic : Prop := IsHFIn (atomDivSet M)

/-- $M$ is *FF-atomic* (finite factorization into atoms). -/
def IsFFAtomic : Prop := IsFFIn (atomDivSet M)

/-- $M$ is *UF-atomic* (unique factorization into atoms). -/
def IsUFAtomic : Prop := IsUFIn (atomDivSet M)

/-- $M$ is *BmF-atomic* (bounded minimal factorization into atoms). -/
def IsBmFAtomic : Prop := IsBmFIn (atomDivSet M)

/-- $M$ is *HmF-atomic* (half-minimal-factorial into atoms). -/
def IsHmFAtomic : Prop := IsHmFIn (atomDivSet M)

/-- $M$ is *FmF-atomic* (finite minimal factorization into atoms). -/
def IsFmFAtomic : Prop := IsFmFIn (atomDivSet M)

/-- $M$ is *UmF-atomic* (unique minimal factorization into atoms). -/
def IsUmFAtomic : Prop := IsUmFIn (atomDivSet M)

lemma isFactorable_def : IsFactorable M = IsFactorableIn (irreducibleDivSet M) := by rfl

lemma isBF_def : IsBF M = IsBFIn (irreducibleDivSet M) := by rfl

lemma isHF_def : IsHF M = IsHFIn (irreducibleDivSet M) := by rfl

lemma isFF_def : IsFF M = IsFFIn (irreducibleDivSet M) := by rfl

lemma isUF_def : IsUF M = IsUFIn (irreducibleDivSet M) := by rfl

lemma isBmF_def : IsBmF M = IsBmFIn (irreducibleDivSet M) := by rfl

lemma isHmF_def : IsHmF M = IsHmFIn (irreducibleDivSet M) := by rfl

lemma isFmF_def : IsFmF M = IsFmFIn (irreducibleDivSet M) := by rfl

lemma isUmF_def : IsUmF M = IsUmFIn (irreducibleDivSet M) := by rfl

lemma isAtomicDiv_def : IsAtomicDiv M = IsFactorableIn (atomDivSet M) := by rfl

lemma isBFAtomic_def : IsBFAtomic M = IsBFIn (atomDivSet M) := by rfl

lemma isHFAtomic_def : IsHFAtomic M = IsHFIn (atomDivSet M) := by rfl

lemma isFFAtomic_def : IsFFAtomic M = IsFFIn (atomDivSet M) := by rfl

lemma isUFAtomic_def : IsUFAtomic M = IsUFIn (atomDivSet M) := by rfl

lemma isBmFAtomic_def : IsBmFAtomic M = IsBmFIn (atomDivSet M) := by rfl

lemma isHmFAtomic_def : IsHmFAtomic M = IsHmFIn (atomDivSet M) := by rfl

lemma isFmFAtomic_def : IsFmFAtomic M = IsFmFIn (atomDivSet M) := by rfl

lemma isUmFAtomic_def : IsUmFAtomic M = IsUmFIn (atomDivSet M) := by rfl

variable {M}

@[simp, grind =] theorem isFactorable_iff :
    IsFactorable M ↔ IsFactorableIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isBF_iff : IsBF M ↔ IsBFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isHF_iff : IsHF M ↔ IsHFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isFF_iff : IsFF M ↔ IsFFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isUF_iff : IsUF M ↔ IsUFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isBmF_iff : IsBmF M ↔ IsBmFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isHmF_iff : IsHmF M ↔ IsHmFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isFmF_iff : IsFmF M ↔ IsFmFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isUmF_iff : IsUmF M ↔ IsUmFIn (irreducibleDivSet M) := Iff.rfl

@[simp, grind =] theorem isAtomicDiv_iff : IsAtomicDiv M ↔ IsFactorableIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isBFAtomic_iff : IsBFAtomic M ↔ IsBFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isHFAtomic_iff : IsHFAtomic M ↔ IsHFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isFFAtomic_iff : IsFFAtomic M ↔ IsFFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isUFAtomic_iff : IsUFAtomic M ↔ IsUFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isBmFAtomic_iff : IsBmFAtomic M ↔ IsBmFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isHmFAtomic_iff : IsHmFAtomic M ↔ IsHmFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isFmFAtomic_iff : IsFmFAtomic M ↔ IsFmFIn (atomDivSet M) := Iff.rfl

@[simp, grind =] theorem isUmFAtomic_iff : IsUmFAtomic M ↔ IsUmFIn (atomDivSet M) := Iff.rfl

end NamedClasses

/-! ### 4. Minimal Factorization Existence, Hierarchy, and Acyclicity -/

section MinimalBasics

variable {M : Type*} [Monoid M]

/-- Every $S$-factorization of $x \in M$ dominates a minimal $S$-factorization of $x$. -/
theorem exists_isMinFactorizationIn_le {S : Set M} {x : M} {w : FreeMonoid M}
    (hw : IsFactorizationIn S x w) :
    ∃ w' : FreeMonoid M, IsMinFactorizationIn S x w' ∧ WordLE w' w := by
  refine wordLT_wf.induction (C := fun u ↦ IsFactorizationIn S x u →
    ∃ w', IsMinFactorizationIn S x w' ∧ WordLE w' u) w (fun u ih hu ↦ ?_) hw
  by_cases hmin : ∀ v : FreeMonoid M, IsFactorizationIn S x v → ¬ WordLT v u
  · exact ⟨u, ⟨hu, hmin⟩, WordLE.refl u⟩
  · push Not at hmin; obtain ⟨v, hv, hvlt⟩ := hmin; obtain ⟨w', hw', hle⟩ := ih v hvlt hv
    exact ⟨w', hw', hle.trans hvlt.1⟩

/-- In an $S$-factorable monoid, every non-unit-divisor admits a minimal $S$-factorization. -/
theorem IsFactorableIn.exists_isMinFactorizationIn {S : Set M} (hS : IsFactorableIn S) {x : M}
    (hx : ¬ IsUnitDivisor x) : ∃ w : FreeMonoid M, IsMinFactorizationIn S x w :=
  let ⟨_, hw⟩ := hS x hx; let ⟨w', hw', _⟩ := exists_isMinFactorizationIn_le hw; ⟨w', hw'⟩

/-- If $S$ contains no unit-divisors, the unique $S$-factorization of $1$ is `1`. -/
theorem isFactorizationIn_one_iff {S : Set M} (hS : ∀ a ∈ S, ¬ IsUnitDivisor a)
    {w : FreeMonoid M} : IsFactorizationIn S 1 w ↔ w = 1 := by
  refine ⟨fun ⟨hwS, hw1⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨isFreeWordOver_one S, map_one _⟩⟩
  by_contra hne; obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ fun hn ↦ hne (FreeMonoid.ext hn)
  exact hS a (hwS a ha)
    (by rw [isUnitDivisor_iff, ← hw1]; exact twoSidedDvd_factorizationHom_of_mem ha)

/-- If $S$ contains no unit-divisors, the unique minimal $S$-factorization of $1$ is `1`. -/
theorem isMinFactorizationIn_one_iff {S : Set M} (hS : ∀ a ∈ S, ¬ IsUnitDivisor a)
    {w : FreeMonoid M} : IsMinFactorizationIn S 1 w ↔ w = 1 := by
  refine ⟨fun h ↦ (isFactorizationIn_one_iff hS).mp h.1, fun h ↦ ?_⟩
  subst h; refine ⟨(isFactorizationIn_one_iff hS).mpr rfl, fun w' hw' hlt ↦ ?_⟩
  rw [(isFactorizationIn_one_iff hS).mp hw'] at hlt; exact WordLT.irrefl 1 hlt

/-- If $S$ contains no unit-divisors, no non-identity unit-divisor admits an $S$-factorization. -/
theorem not_isFactorizationIn_of_isUnitDivisor_of_ne_one {S : Set M}
    (hS : ∀ a ∈ S, ¬ IsUnitDivisor a) {u : M} (hu : IsUnitDivisor u) (hu1 : u ≠ 1)
    (w : FreeMonoid M) : ¬ IsFactorizationIn S u w := by
  rintro ⟨hwS, hwu⟩; by_cases hw1 : w = 1
  · subst hw1; exact hu1 (by simpa using hwu.symm)
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ fun hn ↦ hw1 (FreeMonoid.ext hn)
    exact hS a (hwS a ha) (isUnitDivisor_of_twoSidedDvd
      (hwu ▸ twoSidedDvd_factorizationHom_of_mem ha) hu)

/-- When every divisibility-irreducible of $M$ is a quark, the unique minimal irreducible
factorization of an irreducible $a \in M$ is `FreeMonoid.of a`. -/
theorem isMinFactorizationIn_irreducible_iff_of_quark
    (hq : ∀ a : M, IsIrreducibleDiv a → IsQuarkDiv a) {a : M} (ha : IsIrreducibleDiv a)
    {w : FreeMonoid M} :
    IsMinFactorizationIn (irreducibleDivSet M) a w ↔ w = FreeMonoid.of a := by
  have hna : ¬ IsUnitDivisor a := (isIrreducibleDiv_iff.mp ha).1
  have hof : IsFactorizationIn (irreducibleDivSet M) a (FreeMonoid.of a) :=
    ⟨isFreeWordOver_of.mpr (mem_irreducibleDivSet.mpr ha), factorizationHom_of a⟩
  constructor
  · rintro ⟨⟨hwS, hwa⟩, hmin⟩
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, map_one] at hwa; exact hna (hwa ▸ isUnitDivisor_one)
    have hpos : 0 < (FreeMonoid.toList w).length :=
      List.length_pos_iff.mpr fun hn ↦ hw1 (FreeMonoid.ext hn)
    let b : M := (FreeMonoid.toList w).get ⟨0, hpos⟩
    have hb_mem : b ∈ FreeMonoid.toList w := List.get_mem _ _
    have hb_irr : IsIrreducibleDiv b := by simpa [mem_irreducibleDivSet] using hwS b hb_mem
    have hba : TwoSidedDvd b a := hwa ▸ twoSidedDvd_factorizationHom_of_mem hb_mem
    have hab : TwoSidedDvd a b :=
      ((isQuarkDiv_iff_forall_twoSidedDvd.mp (hq a ha)).2 b hba).resolve_left
        (isIrreducibleDiv_iff.mp hb_irr).1
    have hle : WordLE (FreeMonoid.of a) w := by
      refine ⟨⟨fun _ ↦ ⟨0, hpos⟩, fun {i j} _ ↦ Fin.ext ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hi := i.isLt; have hj := j.isLt; simp at hi hj; omega
      · simp only [FreeMonoid.toList_of, List.length_singleton, Nat.lt_one_iff] at hk
        subst hk; exact twoSidedAssociated_iff.mpr ⟨hab, hba⟩
    have hlen1 : (FreeMonoid.toList w).length = 1 := by
      by_contra hne1; have hgt1 : 1 < freeWordLength w := by rw [freeWordLength_def]; omega
      exact hmin (FreeMonoid.of a) hof
        ⟨hle, fun hba_le ↦ Nat.not_lt.mpr hba_le.length_le (by simpa using hgt1)⟩
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
    have hwc : w = FreeMonoid.of c := FreeMonoid.ext hc
    rw [hwc, factorizationHom_of] at hwa; exact hwc.trans (congrArg FreeMonoid.of hwa)
  · rintro rfl; refine ⟨hof, fun w' ⟨_, hw'a⟩ hlt ↦ ?_⟩
    have hlt' : freeWordLength w' < 1 := by simpa using hlt.length_lt
    have hw'1 : w' = 1 := freeWordLength_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt')
    rw [hw'1, map_one] at hw'a; exact hna (hw'a ▸ isUnitDivisor_one)

private lemma finQuot_of_equiv {P : FreeMonoid M → Prop}
    (hP : ∀ w₁ w₂, P w₁ → P w₂ → WordEquiv w₁ w₂) : ({q : Quotient (wordEquivSetoid M) |
      ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ P w}).Finite := by
  refine Set.Subsingleton.finite fun q₁ ⟨w₁, hq₁, hw₁⟩ q₂ ⟨w₂, hq₂, hw₂⟩ ↦ ?_
  rw [← hq₁, ← hq₂]; exact Quotient.sound (hP w₁ w₂ hw₁ hw₂)

private lemma bddLen_of_finQuot {P : FreeMonoid M → Prop}
    (hfin : ({q : Quotient (wordEquivSetoid M) |
      ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ P w}).Finite) :
    BddAbove {n : ℕ | ∃ w, P w ∧ freeWordLength w = n} := by
  let qLen : Quotient (wordEquivSetoid M) → ℕ :=
    Quotient.lift freeWordLength fun _ _ h ↦ h.length_eq
  refine BddAbove.mono ?_ (hfin.image qLen).bddAbove
  rintro n ⟨w, hw, hn⟩; exact ⟨Quotient.mk (wordEquivSetoid M) w, ⟨w, rfl, hw⟩, hn⟩

omit [Monoid M] in
private lemma bddLen_of_eq {P : FreeMonoid M → Prop}
    (hP : ∀ w₁ w₂, P w₁ → P w₂ → freeWordLength w₁ = freeWordLength w₂) :
    BddAbove {n : ℕ | ∃ w, P w ∧ freeWordLength w = n} :=
  Set.Finite.bddAbove (Set.Subsingleton.finite fun _ ⟨_, hw₁, hn₁⟩ _ ⟨_, hw₂, hn₂⟩ ↦
    hn₁.symm.trans ((hP _ _ hw₁ hw₂).trans hn₂))

/-- Every $S$-UF monoid is $S$-FF. -/
theorem IsUFIn.isFFIn {S : Set M} (h : IsUFIn S) : IsFFIn S :=
  isFFIn_iff.mpr ⟨h.1, fun x ↦ finQuot_of_equiv (h.2 x)⟩

/-- Every $S$-UF monoid is $S$-HF. -/
theorem IsUFIn.isHFIn {S : Set M} (h : IsUFIn S) : IsHFIn S :=
  isHFIn_iff.mpr ⟨h.1, fun x _ _ hw₁ hw₂ ↦ (h.2 x _ _ hw₁ hw₂).length_eq⟩

/-- Every $S$-FF monoid is $S$-BF. -/
theorem IsFFIn.isBFIn {S : Set M} (h : IsFFIn S) : IsBFIn S :=
  isBFIn_iff.mpr ⟨h.1, fun x ↦ bddLen_of_finQuot (h.2 x)⟩

/-- Every $S$-HF monoid is $S$-BF. -/
theorem IsHFIn.isBFIn {S : Set M} (h : IsHFIn S) : IsBFIn S :=
  isBFIn_iff.mpr ⟨h.1, fun x ↦ bddLen_of_eq (h.2 x)⟩

/-- Every $S$-UmF monoid is $S$-FmF. -/
theorem IsUmFIn.isFmFIn {S : Set M} (h : IsUmFIn S) : IsFmFIn S :=
  isFmFIn_iff.mpr ⟨h.1, fun x ↦ finQuot_of_equiv (h.2 x)⟩

/-- Every $S$-UmF monoid is $S$-HmF. -/
theorem IsUmFIn.isHmFIn {S : Set M} (h : IsUmFIn S) : IsHmFIn S :=
  isHmFIn_iff.mpr ⟨h.1, fun x _ _ hw₁ hw₂ ↦ (h.2 x _ _ hw₁ hw₂).length_eq⟩

/-- Every $S$-FmF monoid is $S$-BmF. -/
theorem IsFmFIn.isBmFIn {S : Set M} (h : IsFmFIn S) : IsBmFIn S :=
  isBmFIn_iff.mpr ⟨h.1, fun x ↦ bddLen_of_finQuot (h.2 x)⟩

/-- Every $S$-HmF monoid is $S$-BmF. -/
theorem IsHmFIn.isBmFIn {S : Set M} (h : IsHmFIn S) : IsBmFIn S :=
  isBmFIn_iff.mpr ⟨h.1, fun x ↦ bddLen_of_eq (h.2 x)⟩

/-- Every $S$-BF monoid is $S$-BmF. -/
theorem IsBFIn.isBmFIn {S : Set M} (h : IsBFIn S) : IsBmFIn S := by
  refine isBmFIn_iff.mpr ⟨h.1, fun x ↦ BddAbove.mono ?_ (h.2 x)⟩
  rintro _ ⟨w, hw, hn⟩; exact ⟨w, hw.1, hn⟩

/-- Every $S$-FF monoid is $S$-FmF. -/
theorem IsFFIn.isFmFIn {S : Set M} (h : IsFFIn S) : IsFmFIn S :=
  isFmFIn_iff.mpr ⟨h.1, fun x ↦ (h.2 x).subset fun _ ⟨w, hq, hw⟩ ↦ ⟨w, hq, hw.1⟩⟩

private lemma pos_len_of_nonunit {S : Set M} {a : M}
    (ha : ¬ IsUnit a) {w : FreeMonoid M} (hw : IsFactorizationIn S a w) : 1 ≤ freeWordLength w := by
  by_contra h0; have hw1 : w = 1 := freeWordLength_eq_zero_iff.mp (by omega)
  exact ha ((by simpa [hw1] using hw.2 : 1 = a) ▸ isUnit_one)

/-- Every Dedekind-finite BF monoid is acyclic. -/
theorem isAcyclic_of_isBF_of_isDedekindFinite [IsDedekindFiniteMonoid M]
    (hBF : IsBF M) : IsAcyclic M := by
  rw [isAcyclic_iff]; intro u v x huv hx
  have hnx : ¬ IsUnit x := fun ⟨x', hx'⟩ ↦ by
    subst hx'
    have hu : IsUnit u := isUnitDivisor_iff_isUnit.mp
      (isUnitDivisor_iff.mpr (twoSidedDvd_iff.mpr ⟨(x'⁻¹ : Mˣ), (x' : M) * v, by
        calc ((x'⁻¹ : Mˣ) : M) * u * ((x' : M) * v)
            = (x'⁻¹ : Mˣ) * (u * (x' : M) * v) := by simp only [mul_assoc]
          _ = 1 := by rw [← hx, Units.inv_mul]⟩))
    have hv : IsUnit v := isUnitDivisor_iff_isUnit.mp
      (isUnitDivisor_iff.mpr (twoSidedDvd_iff.mpr ⟨(x'⁻¹ : Mˣ) * u * (x' : M), 1, by
        calc ((x'⁻¹ : Mˣ) * u * (x' : M)) * v * 1
            = (x'⁻¹ : Mˣ) * (u * (x' : M) * v) := by simp only [mul_assoc, mul_one]
          _ = 1 := by rw [← hx, Units.inv_mul]⟩))
    exact huv.elim (fun h ↦ h hu) (fun h ↦ h hv)
  have hpow : ∀ n : ℕ, u ^ n * x * v ^ n = x := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      calc u ^ (n + 1) * x * v ^ (n + 1)
          = u ^ n * (u * x * v) * v ^ n := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = x := by rw [← hx, ih]
  obtain ⟨hfac, hbdd⟩ := isBF_iff.mp hBF; obtain ⟨N, hN⟩ := hbdd x
  have hlarge : ∃ w, IsFactorizationIn (irreducibleDivSet M) x w ∧ N + 1 ≤ freeWordLength w := by
    rcases huv with hnu | hnv
    · obtain ⟨wu, hwu⟩ := hfac u (mt isUnitDivisor_iff_isUnit.mp hnu)
      obtain ⟨wn, hwn⟩ := hfac (x * v ^ (N + 1))
        (mt isUnitDivisor_iff_isUnit.mp fun hu ↦ hnx (isUnit_of_mul_isUnit_left hu))
      refine ⟨wu ^ (N + 1) * wn, ⟨isFreeWordOver_mul.mpr ⟨isFreeWordOver_pow hwu.1 _, hwn.1⟩, by
        rw [map_mul, map_pow, hwu.2, hwn.2, ← mul_assoc, hpow (N + 1)]⟩, by
        rw [freeWordLength_mul, freeWordLength_pow]; exact le_add_of_le_of_nonneg
          (Nat.le_mul_of_pos_right (N + 1) (pos_len_of_nonunit hnu hwu)) (Nat.zero_le _)⟩
    · obtain ⟨wv, hwv⟩ := hfac v (mt isUnitDivisor_iff_isUnit.mp hnv)
      obtain ⟨wn, hwn⟩ := hfac (u ^ (N + 1) * x)
        (mt isUnitDivisor_iff_isUnit.mp fun hu ↦ hnx (isUnit_of_mul_isUnit_right hu))
      refine ⟨wn * wv ^ (N + 1), ⟨isFreeWordOver_mul.mpr ⟨hwn.1, isFreeWordOver_pow hwv.1 _⟩, by
        rw [map_mul, map_pow, hwn.2, hwv.2, hpow (N + 1)]⟩, by
        rw [freeWordLength_mul, freeWordLength_pow]; exact le_add_of_nonneg_of_le (Nat.zero_le _)
          (Nat.le_mul_of_pos_right (N + 1) (pos_len_of_nonunit hnv hwv))⟩
  obtain ⟨w, hw, _⟩ := hlarge; have hle : freeWordLength w ≤ N := hN ⟨w, hw, rfl⟩; omega

end MinimalBasics

/-! ### 5. Divisor-Closed Submonoids, Isomorphisms, and Opposite Monoids -/

section TransportHelpers

private lemma wordLE_map_iff_of {A B : Type*} [Monoid A] [Monoid B] (f : A → B)
    (hf : ∀ x y : A, TwoSidedAssociated (f x) (f y) ↔ TwoSidedAssociated x y)
    {a b : FreeMonoid A} : WordLE (FreeMonoid.map f a) (FreeMonoid.map f b) ↔ WordLE a b := by
  have hla : (FreeMonoid.toList (FreeMonoid.map f a)).length = a.toList.length := by simp
  have hlb : (FreeMonoid.toList (FreeMonoid.map f b)).length = b.toList.length := by simp
  have cinj : ∀ {m n : ℕ} (h : m = n) {i j : Fin m}, i.cast h = j.cast h → i = j :=
    fun _ _ _ hij ↦ Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val hij)
  constructor
  · rintro ⟨g, hg⟩; refine ⟨⟨fun i ↦ (g (i.cast hla.symm)).cast hlb, fun i j hij ↦
      cinj _ (g.injective (cinj _ hij))⟩, fun i ↦ ?_⟩
    have hi := hg (i.cast hla.symm); rw [List.get_eq_getElem, List.get_eq_getElem] at hi ⊢
    simp only [FreeMonoid.toList_map, List.getElem_map] at hi; exact (hf _ _).mp hi
  · rintro ⟨g, hg⟩; refine ⟨⟨fun i ↦ (g (i.cast hla)).cast hlb.symm, fun i j hij ↦
      cinj _ (g.injective (cinj _ hij))⟩, fun i ↦ ?_⟩
    have hi := hg (i.cast hla); rw [List.get_eq_getElem, List.get_eq_getElem] at hi ⊢
    simp only [FreeMonoid.toList_map, List.getElem_map]; exact (hf _ _).mpr hi

private lemma tFin_imp {M N : Type*} [Monoid M] [Monoid N] (eM : M ≃ N)
    (eW : FreeMonoid M ≃ FreeMonoid N) {P : M → FreeMonoid M → Prop} {Q : N → FreeMonoid N → Prop}
    (heq : ∀ w₁ w₂, WordEquiv (eW w₁) (eW w₂) ↔ WordEquiv w₁ w₂)
    (hPQ : ∀ x w, Q (eM x) (eW w) ↔ P x w) (h : ∀ y, ({q : Quotient (wordEquivSetoid N) |
      ∃ w', Quotient.mk (wordEquivSetoid N) w' = q ∧ Q y w'}).Finite) (x : M) :
    ({q : Quotient (wordEquivSetoid M) | ∃ w, Quotient.mk _ w = q ∧ P x w}).Finite := by
  let fQ : Quotient (wordEquivSetoid M) → Quotient (wordEquivSetoid N) :=
    Quotient.lift (fun w ↦ Quotient.mk _ (eW w)) fun _ _ h ↦ Quotient.sound ((heq _ _).mpr h)
  have hfQ_inj : Function.Injective fQ := Quotient.ind fun _ ↦ Quotient.ind fun _ hab ↦
    Quotient.sound ((heq _ _).mp (Quotient.exact hab))
  refine Set.Finite.of_finite_image ((h (eM x)).subset ?_) hfQ_inj.injOn
  rintro qN ⟨qM, ⟨w, rfl, hw⟩, rfl⟩; exact ⟨eW w, rfl, (hPQ x w).mpr hw⟩

section
variable {M N : Type*} (eM : M ≃ N) (eW : FreeMonoid M ≃ FreeMonoid N)

private lemma tBdd {P : M → FreeMonoid M → Prop} {Q : N → FreeMonoid N → Prop}
    (hl : ∀ w, freeWordLength (eW w) = freeWordLength w) (hPQ : ∀ x w, Q (eM x) (eW w) ↔ P x w) :
    (∀ x, BddAbove {n | ∃ w, P x w ∧ freeWordLength w = n}) ↔
      (∀ y, BddAbove {n | ∃ w', Q y w' ∧ freeWordLength w' = n}) := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eM.surjective y; refine BddAbove.mono ?_ (h x); rintro n ⟨w', hw', hn⟩
    obtain ⟨w, rfl⟩ := eW.surjective w'; exact ⟨w, (hPQ x w).mp hw', (hl w).symm.trans hn⟩
  · refine BddAbove.mono ?_ (h (eM x)); rintro n ⟨w, hw, hn⟩
    exact ⟨eW w, (hPQ x w).mpr hw, (hl w).trans hn⟩

private lemma tLen {P : M → FreeMonoid M → Prop} {Q : N → FreeMonoid N → Prop}
    (hl : ∀ w, freeWordLength (eW w) = freeWordLength w) (hPQ : ∀ x w, Q (eM x) (eW w) ↔ P x w) :
    (∀ x w₁ w₂, P x w₁ → P x w₂ → freeWordLength w₁ = freeWordLength w₂) ↔
      (∀ y w₁' w₂', Q y w₁' → Q y w₂' → freeWordLength w₁' = freeWordLength w₂') := by
  refine ⟨fun h y w₁' w₂' hw₁ hw₂ ↦ ?_, fun h x w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eM.surjective y; obtain ⟨w₁, rfl⟩ := eW.surjective w₁'
    obtain ⟨w₂, rfl⟩ := eW.surjective w₂'; rw [hl w₁, hl w₂]
    exact h x w₁ w₂ ((hPQ x w₁).mp hw₁) ((hPQ x w₂).mp hw₂)
  · rw [← hl w₁, ← hl w₂]
    exact h (eM x) (eW w₁) (eW w₂) ((hPQ x w₁).mpr hw₁) ((hPQ x w₂).mpr hw₂)

variable [Monoid M] [Monoid N]

private lemma tFac {S : Set M} {T : Set N} (hu : ∀ x : M, IsUnitDivisor (eM x) ↔ IsUnitDivisor x)
    (hf : ∀ x w, IsFactorizationIn T (eM x) (eW w) ↔ IsFactorizationIn S x w) :
    IsFactorableIn S ↔ IsFactorableIn T := by
  rw [isFactorableIn_iff, isFactorableIn_iff]; refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eM.surjective y; obtain ⟨w, hw⟩ := h x (mt (hu x).mpr hy)
    exact ⟨eW w, (hf x w).mpr hw⟩
  · obtain ⟨w', hw'⟩ := h (eM x) (mt (hu x).mp hx); obtain ⟨w, rfl⟩ := eW.surjective w'
    exact ⟨w, (hf x w).mp hw'⟩

private lemma tFin {P : M → FreeMonoid M → Prop} {Q : N → FreeMonoid N → Prop}
    (heq : ∀ w₁ w₂, WordEquiv (eW w₁) (eW w₂) ↔ WordEquiv w₁ w₂)
    (hPQ : ∀ x w, Q (eM x) (eW w) ↔ P x w) :
    (∀ x, ({q : Quotient (wordEquivSetoid M) | ∃ w, Quotient.mk _ w = q ∧ P x w}).Finite) ↔
      (∀ y, ({q : Quotient (wordEquivSetoid N) | ∃ w', Quotient.mk _ w' = q ∧ Q y w'}).Finite) :=
  ⟨fun h ↦ tFin_imp eM.symm eW.symm (fun _ _ ↦ by rw [← heq]; simp)
      (fun y w' ↦ by obtain ⟨x, rfl⟩ := eM.surjective y; obtain ⟨w, rfl⟩ := eW.surjective w'
                     simpa using (hPQ x w).symm) h, fun h ↦ tFin_imp eM eW heq hPQ h⟩

private lemma tUEq {P : M → FreeMonoid M → Prop} {Q : N → FreeMonoid N → Prop}
    (heq : ∀ w₁ w₂, WordEquiv (eW w₁) (eW w₂) ↔ WordEquiv w₁ w₂)
    (hPQ : ∀ x w, Q (eM x) (eW w) ↔ P x w) :
    (∀ x w₁ w₂, P x w₁ → P x w₂ → WordEquiv w₁ w₂) ↔
      (∀ y w₁' w₂', Q y w₁' → Q y w₂' → WordEquiv w₁' w₂') := by
  refine ⟨fun h y w₁' w₂' hw₁ hw₂ ↦ ?_, fun h x w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eM.surjective y; obtain ⟨w₁, rfl⟩ := eW.surjective w₁'
    obtain ⟨w₂, rfl⟩ := eW.surjective w₂'
    exact (heq w₁ w₂).mpr (h x w₁ w₂ ((hPQ x w₁).mp hw₁) ((hPQ x w₂).mp hw₂))
  · exact (heq w₁ w₂).mp (h (eM x) (eW w₁) (eW w₂) ((hPQ x w₁).mpr hw₁) ((hPQ x w₂).mpr hw₂))

private lemma tMin {S : Set M} {T : Set N} (hle : ∀ a b, WordLE (eW a) (eW b) ↔ WordLE a b)
    (hf : ∀ x w, IsFactorizationIn T (eM x) (eW w) ↔ IsFactorizationIn S x w) {x : M} {w} :
    IsMinFactorizationIn T (eM x) (eW w) ↔ IsMinFactorizationIn S x w := by
  rw [isMinFactorizationIn_iff, isMinFactorizationIn_iff, hf]
  refine and_congr_right fun _ ↦ ⟨fun h w' hw' hlt ↦ h (eW w') ((hf x w').mpr hw')
    ⟨(hle _ _).mpr hlt.1, mt (hle _ _).mp hlt.2⟩, fun h w' hw' hlt ↦ by
      obtain ⟨u, rfl⟩ := eW.surjective w'
      exact h u ((hf x u).mp hw') ⟨(hle _ _).mp hlt.1, mt (hle _ _).mpr hlt.2⟩⟩
end

end TransportHelpers

section DivisorClosedTransfer

variable {M : Type*} [Monoid M] {S : Submonoid M}

private lemma exists_list_map_of_mem :
    ∀ l : List M, (∀ a ∈ l, a ∈ S) → ∃ lS : List S, lS.map S.subtype = l
  | [], _ => ⟨[], rfl⟩
  | a :: l, hl => let ⟨lS, hlS⟩ := exists_list_map_of_mem l fun b hb ↦ hl b (by simp [hb])
    ⟨⟨a, hl a (by simp)⟩ :: lS, by rw [List.map_cons, hlS]; rfl⟩

private lemma dc_wordLE (hS : IsDivisorClosed S) {a b : FreeMonoid S} :
    WordLE (FreeMonoid.map S.subtype a) (FreeMonoid.map S.subtype b) ↔ WordLE a b :=
  wordLE_map_iff_of S.subtype fun _ _ ↦ hS.twoSidedAssociated_iff.symm

private lemma dc_wordEquiv (hS : IsDivisorClosed S) {a b : FreeMonoid S} :
    WordEquiv (FreeMonoid.map S.subtype a) (FreeMonoid.map S.subtype b) ↔ WordEquiv a b :=
  and_congr (dc_wordLE hS) (dc_wordLE hS)

private lemma dc_fac {T : Set M} {x : S} {w : FreeMonoid S} :
    IsFactorizationIn T (x : M) (FreeMonoid.map S.subtype w) ↔
      IsFactorizationIn (S.subtype ⁻¹' T) x w := by
  have hhom : factorizationHom M (FreeMonoid.map S.subtype w) = (factorizationHom S w : M) :=
    DFunLike.congr_fun (f := (factorizationHom M).comp (FreeMonoid.map S.subtype))
      (g := S.subtype.comp (factorizationHom S)) (FreeMonoid.hom_eq fun y ↦ by simp) w
  refine ⟨fun ⟨hwT, hwx⟩ ↦ ⟨fun y hy ↦ hwT y ?_, Subtype.ext (hhom ▸ hwx)⟩,
    fun ⟨hwT, hwx⟩ ↦ ⟨fun y hy ↦ ?_, by rw [hhom, hwx]⟩⟩
  · rw [FreeMonoid.toList_map]; exact List.mem_map_of_mem hy
  · simp only [FreeMonoid.toList_map, List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact hwT z hz

private lemma dc_lift (hS : IsDivisorClosed S) {T : Set M} {x : S} {w : FreeMonoid M}
    (hw : IsFactorizationIn T (x : M) w) : ∃ wS : FreeMonoid S,
      FreeMonoid.map S.subtype wS = w ∧ IsFactorizationIn (S.subtype ⁻¹' T) x wS := by
  obtain ⟨lS, hlS⟩ := exists_list_map_of_mem (FreeMonoid.toList w) fun a ha ↦
    isDivisorClosed_iff.mp hS (x : M) a x.2 (hw.2 ▸ twoSidedDvd_factorizationHom_of_mem ha)
  have hmap : FreeMonoid.map S.subtype (FreeMonoid.ofList lS) = w := FreeMonoid.ext (by simpa)
  exact ⟨FreeMonoid.ofList lS, hmap, dc_fac.mp (hmap.symm ▸ hw)⟩

private lemma dc_min (hS : IsDivisorClosed S) {T : Set M} {x : S} {w : FreeMonoid S} :
    IsMinFactorizationIn T (x : M) (FreeMonoid.map S.subtype w) ↔
      IsMinFactorizationIn (S.subtype ⁻¹' T) x w := by
  rw [isMinFactorizationIn_iff, isMinFactorizationIn_iff, dc_fac]
  refine and_congr_right fun _ ↦ ⟨fun h w' hw' hlt ↦ h (FreeMonoid.map S.subtype w')
    (dc_fac.mpr hw') ⟨(dc_wordLE hS).mpr hlt.1, mt (dc_wordLE hS).mp hlt.2⟩,
    fun h wM hwM hlt ↦ by obtain ⟨w', rfl, hw'⟩ := dc_lift hS hwM
                          exact h w' hw' ⟨(dc_wordLE hS).mp hlt.1, mt (dc_wordLE hS).mpr hlt.2⟩⟩

private lemma dc_bdd {P : S → FreeMonoid S → Prop} {Q : M → FreeMonoid M → Prop}
    (hPQ : ∀ x w, P x w → Q (x : M) (FreeMonoid.map S.subtype w))
    (hb : ∀ y, BddAbove {n | ∃ w, Q y w ∧ freeWordLength w = n}) (x : S) :
    BddAbove {n | ∃ w, P x w ∧ freeWordLength w = n} := by
  refine BddAbove.mono ?_ (hb (x : M))
  rintro _ ⟨w, hw, hn⟩
  exact ⟨FreeMonoid.map S.subtype w, hPQ x w hw, by simpa [freeWordLength_map]⟩

private lemma dc_len {P : S → FreeMonoid S → Prop} {Q : M → FreeMonoid M → Prop}
    (hPQ : ∀ x w, P x w → Q (x : M) (FreeMonoid.map S.subtype w))
    (hl : ∀ y w₁ w₂, Q y w₁ → Q y w₂ → freeWordLength w₁ = freeWordLength w₂)
    (x : S) (w₁ w₂ : FreeMonoid S) (h₁ : P x w₁) (h₂ : P x w₂) :
    freeWordLength w₁ = freeWordLength w₂ := by
  rw [← freeWordLength_map S.subtype w₁, ← freeWordLength_map S.subtype w₂]
  exact hl (x : M) _ _ (hPQ x w₁ h₁) (hPQ x w₂ h₂)

private lemma dc_fin (hS : IsDivisorClosed S) {P : FreeMonoid S → Prop} {Q : FreeMonoid M → Prop}
    (hPQ : ∀ w, P w → Q (FreeMonoid.map S.subtype w)) (hfin : ({q : Quotient (wordEquivSetoid M) |
      ∃ w, Quotient.mk (wordEquivSetoid M) w = q ∧ Q w}).Finite) :
    ({q : Quotient (wordEquivSetoid S) | ∃ w, Quotient.mk _ w = q ∧ P w}).Finite := by
  let fQ : Quotient (wordEquivSetoid S) → Quotient (wordEquivSetoid M) :=
    Quotient.lift (fun w ↦ Quotient.mk _ (FreeMonoid.map S.subtype w))
      fun _ _ heq ↦ Quotient.sound ((dc_wordEquiv hS).mpr heq)
  have hfQ_inj : Function.Injective fQ := Quotient.ind fun _ ↦ Quotient.ind fun _ hab ↦
    Quotient.sound ((dc_wordEquiv hS).mp (Quotient.exact hab))
  refine Set.Finite.of_finite_image (hfin.subset ?_) hfQ_inj.injOn
  rintro qM ⟨qS, ⟨w, rfl, hw⟩, rfl⟩; exact ⟨FreeMonoid.map S.subtype w, rfl, hPQ w hw⟩

private lemma dc_facIn (hS : IsDivisorClosed S) {T : Set M} (h : IsFactorableIn T) :
    IsFactorableIn (S.subtype ⁻¹' T) := fun x hx ↦
  let ⟨_, hwM⟩ := h (x : M) (mt hS.isUnitDivisor_iff.mpr hx)
  let ⟨w, _, hw⟩ := dc_lift hS hwM; ⟨w, hw⟩

private lemma preimage_irr (hS : IsDivisorClosed S) :
    S.subtype ⁻¹' irreducibleDivSet M = irreducibleDivSet S := by
  ext _; simp only [Set.mem_preimage, mem_irreducibleDivSet, Submonoid.coe_subtype,
    hS.isIrreducibleDiv_iff]

/-- Divisor-closed submonoids inherit `Monoid.IsFactorable`. -/
theorem IsDivisorClosed.isFactorable (hS : IsDivisorClosed S) (h : IsFactorable M) :
    IsFactorable S := by rw [isFactorable_iff, ← preimage_irr hS]; exact dc_facIn hS h

/-- Divisor-closed submonoids inherit `Monoid.IsBF`. -/
theorem IsDivisorClosed.isBF (hS : IsDivisorClosed S) (h : IsBF M) : IsBF S := by
  rw [isBF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, dc_bdd (fun _ _ ↦ dc_fac.mpr) h.2⟩

/-- Divisor-closed submonoids inherit `Monoid.IsHF`. -/
theorem IsDivisorClosed.isHF (hS : IsDivisorClosed S) (h : IsHF M) : IsHF S := by
  rw [isHF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, dc_len (fun _ _ ↦ dc_fac.mpr) h.2⟩

/-- Divisor-closed submonoids inherit `Monoid.IsFF`. -/
theorem IsDivisorClosed.isFF (hS : IsDivisorClosed S) (h : IsFF M) : IsFF S := by
  rw [isFF_iff, ← preimage_irr hS]
  exact ⟨dc_facIn hS h.1, fun x ↦ dc_fin hS (fun _ ↦ dc_fac.mpr) (h.2 x)⟩

/-- Divisor-closed submonoids inherit `Monoid.IsUF`. -/
theorem IsDivisorClosed.isUF (hS : IsDivisorClosed S) (h : IsUF M) : IsUF S := by
  rw [isUF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, fun x _ _ hw₁ hw₂ ↦
    (dc_wordEquiv hS).mp (h.2 (x : M) _ _ (dc_fac.mpr hw₁) (dc_fac.mpr hw₂))⟩

/-- Divisor-closed submonoids inherit `Monoid.IsBmF`. -/
theorem IsDivisorClosed.isBmF (hS : IsDivisorClosed S) (h : IsBmF M) : IsBmF S := by
  rw [isBmF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, dc_bdd (fun _ _ ↦ (dc_min hS).mpr) h.2⟩

/-- Divisor-closed submonoids inherit `Monoid.IsHmF`. -/
theorem IsDivisorClosed.isHmF (hS : IsDivisorClosed S) (h : IsHmF M) : IsHmF S := by
  rw [isHmF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, dc_len (fun _ _ ↦ (dc_min hS).mpr) h.2⟩

/-- Divisor-closed submonoids inherit `Monoid.IsFmF`. -/
theorem IsDivisorClosed.isFmF (hS : IsDivisorClosed S) (h : IsFmF M) : IsFmF S := by
  rw [isFmF_iff, ← preimage_irr hS]
  exact ⟨dc_facIn hS h.1, fun x ↦ dc_fin hS (fun _ ↦ (dc_min hS).mpr) (h.2 x)⟩

/-- Divisor-closed submonoids inherit `Monoid.IsUmF`. -/
theorem IsDivisorClosed.isUmF (hS : IsDivisorClosed S) (h : IsUmF M) : IsUmF S := by
  rw [isUmF_iff, ← preimage_irr hS]; exact ⟨dc_facIn hS h.1, fun x _ _ hw₁ hw₂ ↦
    (dc_wordEquiv hS).mp (h.2 (x : M) _ _ ((dc_min hS).mpr hw₁) ((dc_min hS).mpr hw₂))⟩

end DivisorClosedTransfer

section MulEquivCongr
variable {M N : Type*} [Monoid M] [Monoid N]

private abbrev fmc (e : M ≃* N) : FreeMonoid M ≃ FreeMonoid N :=
  (FreeMonoid.freeMonoidCongr e.toEquiv).toEquiv

private lemma wleCongr (e : M ≃* N) {a b : FreeMonoid M} :
    WordLE (fmc e a) (fmc e b) ↔ WordLE a b :=
  wordLE_map_iff_of e fun _ _ ↦ twoSidedAssociated_map_iff e

private lemma weqCongr (e : M ≃* N) (w₁ w₂ : FreeMonoid M) :
    WordEquiv (fmc e w₁) (fmc e w₂) ↔ WordEquiv w₁ w₂ := and_congr (wleCongr e) (wleCongr e)

private lemma facCongr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S)
    (x : M) (w : FreeMonoid M) : IsFactorizationIn T (e x) (fmc e w) ↔ IsFactorizationIn S x w := by
  simp only [isFactorizationIn_iff, isFreeWordOver_iff, fmc, FreeMonoid.freeMonoidCongr,
    Equiv.coe_fn_mk, FreeMonoid.toList_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr (forall₂_congr fun a _ ↦ hST a) ?_
  have hhom : factorizationHom N (FreeMonoid.map e.toEquiv w) = e (factorizationHom M w) :=
    DFunLike.congr_fun (f := (factorizationHom N).comp (FreeMonoid.map e.toEquiv))
      (g := e.toMonoidHom.comp (factorizationHom M)) (FreeMonoid.hom_eq fun y ↦ by simp) w
  rw [hhom, e.injective.eq_iff]

private lemma minCongr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) (x : M)
    (w : FreeMonoid M) : IsMinFactorizationIn T (e x) (fmc e w) ↔ IsMinFactorizationIn S x w :=
  tMin e.toEquiv (fmc e) (fun _ _ ↦ wleCongr e) (facCongr e hST)

private lemma lenCongr (e : M ≃* N) (w : FreeMonoid M) :
    freeWordLength (fmc e w) = freeWordLength w := by
  simp [fmc, FreeMonoid.freeMonoidCongr, freeWordLength_map]

theorem isFactorableIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsFactorableIn S ↔ IsFactorableIn T :=
  tFac e.toEquiv (fmc e) (fun _ ↦ isUnitDivisor_map_iff e) (facCongr e hST)

theorem isBFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsBFIn S ↔ IsBFIn T :=
  and_congr (isFactorableIn_congr e hST) (tBdd e.toEquiv (fmc e) (lenCongr e) (facCongr e hST))

theorem isHFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsHFIn S ↔ IsHFIn T :=
  and_congr (isFactorableIn_congr e hST) (tLen e.toEquiv (fmc e) (lenCongr e) (facCongr e hST))

theorem isFFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsFFIn S ↔ IsFFIn T :=
  and_congr (isFactorableIn_congr e hST) (tFin e.toEquiv (fmc e) (weqCongr e) (facCongr e hST))

theorem isUFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsUFIn S ↔ IsUFIn T :=
  and_congr (isFactorableIn_congr e hST) (tUEq e.toEquiv (fmc e) (weqCongr e) (facCongr e hST))

theorem isBmFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsBmFIn S ↔ IsBmFIn T :=
  and_congr (isFactorableIn_congr e hST) (tBdd e.toEquiv (fmc e) (lenCongr e) (minCongr e hST))

theorem isHmFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsHmFIn S ↔ IsHmFIn T :=
  and_congr (isFactorableIn_congr e hST) (tLen e.toEquiv (fmc e) (lenCongr e) (minCongr e hST))

theorem isFmFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsFmFIn S ↔ IsFmFIn T :=
  and_congr (isFactorableIn_congr e hST) (tFin e.toEquiv (fmc e) (weqCongr e) (minCongr e hST))

theorem isUmFIn_congr (e : M ≃* N) {S : Set M} {T : Set N} (hST : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsUmFIn S ↔ IsUmFIn T :=
  and_congr (isFactorableIn_congr e hST) (tUEq e.toEquiv (fmc e) (weqCongr e) (minCongr e hST))

/-- Multiplicative equivalences preserve `Monoid.IsFactorable`. -/
theorem isFactorable_congr (e : M ≃* N) : IsFactorable M ↔ IsFactorable N :=
  isFactorableIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsBF`. -/
theorem isBF_congr (e : M ≃* N) : IsBF M ↔ IsBF N :=
  isBFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsHF`. -/
theorem isHF_congr (e : M ≃* N) : IsHF M ↔ IsHF N :=
  isHFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsFF`. -/
theorem isFF_congr (e : M ≃* N) : IsFF M ↔ IsFF N :=
  isFFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsUF`. -/
theorem isUF_congr (e : M ≃* N) : IsUF M ↔ IsUF N :=
  isUFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsBmF`. -/
theorem isBmF_congr (e : M ≃* N) : IsBmF M ↔ IsBmF N :=
  isBmFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsHmF`. -/
theorem isHmF_congr (e : M ≃* N) : IsHmF M ↔ IsHmF N :=
  isHmFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsFmF`. -/
theorem isFmF_congr (e : M ≃* N) : IsFmF M ↔ IsFmF N :=
  isFmFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsUmF`. -/
theorem isUmF_congr (e : M ≃* N) : IsUmF M ↔ IsUmF N :=
  isUmFIn_congr e fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsAtomicDiv`. -/
theorem isAtomicDiv_congr (e : M ≃* N) : IsAtomicDiv M ↔ IsAtomicDiv N :=
  isFactorableIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsBFAtomic`. -/
theorem isBFAtomic_congr (e : M ≃* N) : IsBFAtomic M ↔ IsBFAtomic N :=
  isBFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsHFAtomic`. -/
theorem isHFAtomic_congr (e : M ≃* N) : IsHFAtomic M ↔ IsHFAtomic N :=
  isHFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsFFAtomic`. -/
theorem isFFAtomic_congr (e : M ≃* N) : IsFFAtomic M ↔ IsFFAtomic N :=
  isFFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsUFAtomic`. -/
theorem isUFAtomic_congr (e : M ≃* N) : IsUFAtomic M ↔ IsUFAtomic N :=
  isUFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsBmFAtomic`. -/
theorem isBmFAtomic_congr (e : M ≃* N) : IsBmFAtomic M ↔ IsBmFAtomic N :=
  isBmFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsHmFAtomic`. -/
theorem isHmFAtomic_congr (e : M ≃* N) : IsHmFAtomic M ↔ IsHmFAtomic N :=
  isHmFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsFmFAtomic`. -/
theorem isFmFAtomic_congr (e : M ≃* N) : IsFmFAtomic M ↔ IsFmFAtomic N :=
  isFmFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

/-- Multiplicative equivalences preserve `Monoid.IsUmFAtomic`. -/
theorem isUmFAtomic_congr (e : M ≃* N) : IsUmFAtomic M ↔ IsUmFAtomic N :=
  isUmFIn_congr e fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_map_iff]

end MulEquivCongr

section MulOppositeInvariance
private def wordRevOp (M : Type*) : FreeMonoid M ≃ FreeMonoid Mᵐᵒᵖ where
  toFun w := FreeMonoid.ofList ((FreeMonoid.toList w).reverse.map MulOpposite.op)
  invFun w := FreeMonoid.ofList ((FreeMonoid.toList w).reverse.map MulOpposite.unop)
  left_inv w := FreeMonoid.ext (by simp [List.map_reverse])
  right_inv w := FreeMonoid.ext (by simp [List.map_reverse])

private lemma lenRevOp {M : Type*} (w : FreeMonoid M) :
    freeWordLength (wordRevOp M w) = freeWordLength w := by simp [wordRevOp, freeWordLength_def]
variable {M : Type*} [Monoid M]
private abbrev wop (M : Type*) := wordRevOp M

private abbrev opE {M : Type*} : M ≃ Mᵐᵒᵖ := MulOpposite.opEquiv

private lemma wleRevOp {a b : FreeMonoid M} : WordLE (wop M a) (wop M b) ↔ WordLE a b := by
  have hp : ∀ w : FreeMonoid M, WordEquiv (wop M w) (FreeMonoid.map MulOpposite.op w) :=
    fun w ↦ wordLE_of_perm ((List.reverse_perm (FreeMonoid.toList w)).map MulOpposite.op)
  have hm : WordLE (FreeMonoid.map MulOpposite.op a) (FreeMonoid.map MulOpposite.op b) ↔
      WordLE a b := wordLE_map_iff_of MulOpposite.op fun _ _ ↦ twoSidedAssociated_op_iff
  rw [← hm]
  exact ⟨fun h ↦ (hp a).2.trans (h.trans (hp b).1), fun h ↦ (hp a).1.trans (h.trans (hp b).2)⟩

private lemma weqRevOp (w₁ w₂ : FreeMonoid M) :
    WordEquiv (wop M w₁) (wop M w₂) ↔ WordEquiv w₁ w₂ := and_congr wleRevOp wleRevOp

private lemma facRevOp {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S)
    (x : M) (w : FreeMonoid M) :
    IsFactorizationIn T (MulOpposite.op x) (wop M w) ↔ IsFactorizationIn S x w := by
  simp only [isFactorizationIn_iff, isFreeWordOver_iff, wop, wordRevOp, Equiv.coe_fn_mk,
    List.mem_map, List.mem_reverse, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr (forall₂_congr fun a _ ↦ hST a) ?_
  have aux : ∀ l : List M, (l.reverse.map MulOpposite.op).prod = MulOpposite.op l.prod :=
    fun l ↦ by induction l with
      | nil => simp | cons y ys ih => simp only [List.reverse_cons, List.map_append,
          List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
          mul_one, MulOpposite.op_mul, ih]
  rw [← factorizationHom_toList, ← factorizationHom_toList]
  change ((FreeMonoid.toList w).reverse.map MulOpposite.op).prod = _ ↔ _
  rw [aux, MulOpposite.op_injective.eq_iff]

private lemma minRevOp {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) (x : M)
    (w : FreeMonoid M) : IsMinFactorizationIn T (MulOpposite.op x) (wop M w) ↔
    IsMinFactorizationIn S x w := tMin opE (wop M) (fun _ _ ↦ wleRevOp) (facRevOp hST)

theorem isFactorableIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ}
    (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) : IsFactorableIn T ↔ IsFactorableIn S :=
  (tFac opE (wop M) (fun _ ↦ isUnitDivisor_op_iff) (facRevOp hST)).symm

theorem isBFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsBFIn T ↔ IsBFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tBdd opE (wop M) lenRevOp (facRevOp hST))).symm

theorem isHFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsHFIn T ↔ IsHFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tLen opE (wop M) lenRevOp (facRevOp hST))).symm

theorem isFFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsFFIn T ↔ IsFFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tFin opE (wop M) weqRevOp (facRevOp hST))).symm

theorem isUFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsUFIn T ↔ IsUFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tUEq opE (wop M) weqRevOp (facRevOp hST))).symm

theorem isBmFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsBmFIn T ↔ IsBmFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tBdd opE (wop M) lenRevOp (minRevOp hST))).symm

theorem isHmFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsHmFIn T ↔ IsHmFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tLen opE (wop M) lenRevOp (minRevOp hST))).symm

theorem isFmFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsFmFIn T ↔ IsFmFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tFin opE (wop M) weqRevOp (minRevOp hST))).symm

theorem isUmFIn_op_iff {S : Set M} {T : Set Mᵐᵒᵖ} (hST : ∀ x, MulOpposite.op x ∈ T ↔ x ∈ S) :
    IsUmFIn T ↔ IsUmFIn S :=
  (and_congr (isFactorableIn_op_iff hST).symm (tUEq opE (wop M) weqRevOp (minRevOp hST))).symm

/-- Passing to `MulOpposite` preserves `Monoid.IsFactorable`. -/
theorem isFactorable_op_iff : IsFactorable Mᵐᵒᵖ ↔ IsFactorable M :=
  isFactorableIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsBF`. -/
theorem isBF_op_iff : IsBF Mᵐᵒᵖ ↔ IsBF M :=
  isBFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsHF`. -/
theorem isHF_op_iff : IsHF Mᵐᵒᵖ ↔ IsHF M :=
  isHFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsFF`. -/
theorem isFF_op_iff : IsFF Mᵐᵒᵖ ↔ IsFF M :=
  isFFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsUF`. -/
theorem isUF_op_iff : IsUF Mᵐᵒᵖ ↔ IsUF M :=
  isUFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsBmF`. -/
theorem isBmF_op_iff : IsBmF Mᵐᵒᵖ ↔ IsBmF M :=
  isBmFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsHmF`. -/
theorem isHmF_op_iff : IsHmF Mᵐᵒᵖ ↔ IsHmF M :=
  isHmFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsFmF`. -/
theorem isFmF_op_iff : IsFmF Mᵐᵒᵖ ↔ IsFmF M :=
  isFmFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsUmF`. -/
theorem isUmF_op_iff : IsUmF Mᵐᵒᵖ ↔ IsUmF M :=
  isUmFIn_op_iff fun _ ↦ by simp only [mem_irreducibleDivSet, isIrreducibleDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsAtomicDiv`. -/
theorem isAtomicDiv_op_iff : IsAtomicDiv Mᵐᵒᵖ ↔ IsAtomicDiv M :=
  isFactorableIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsBFAtomic`. -/
theorem isBFAtomic_op_iff : IsBFAtomic Mᵐᵒᵖ ↔ IsBFAtomic M :=
  isBFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsHFAtomic`. -/
theorem isHFAtomic_op_iff : IsHFAtomic Mᵐᵒᵖ ↔ IsHFAtomic M :=
  isHFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsFFAtomic`. -/
theorem isFFAtomic_op_iff : IsFFAtomic Mᵐᵒᵖ ↔ IsFFAtomic M :=
  isFFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsUFAtomic`. -/
theorem isUFAtomic_op_iff : IsUFAtomic Mᵐᵒᵖ ↔ IsUFAtomic M :=
  isUFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsBmFAtomic`. -/
theorem isBmFAtomic_op_iff : IsBmFAtomic Mᵐᵒᵖ ↔ IsBmFAtomic M :=
  isBmFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsHmFAtomic`. -/
theorem isHmFAtomic_op_iff : IsHmFAtomic Mᵐᵒᵖ ↔ IsHmFAtomic M :=
  isHmFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsFmFAtomic`. -/
theorem isFmFAtomic_op_iff : IsFmFAtomic Mᵐᵒᵖ ↔ IsFmFAtomic M :=
  isFmFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsUmFAtomic`. -/
theorem isUmFAtomic_op_iff : IsUmFAtomic Mᵐᵒᵖ ↔ IsUmFAtomic M :=
  isUmFIn_op_iff fun _ ↦ by simp only [mem_atomDivSet, isAtomDiv_op_iff]

end MulOppositeInvariance

end Monoid

end PaperLib
