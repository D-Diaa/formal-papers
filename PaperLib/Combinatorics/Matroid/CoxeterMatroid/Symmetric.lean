module

public import PaperLib.Combinatorics.Matroid.CoxeterMatroid.Basic
public import PaperLib.GroupTheory.Perm.Bruhat

import PaperLib.Combinatorics.CoxeterPoset.BhzOrder
import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.GroupTheory.Coxeter.ParabolicLattice
import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# Type-A Symmetric-Group Coxeter Matroids, Grassmannian Quotients, and Basis Exchange

This module specializes general Coxeter matroids to the type-$A_{n-1}$ symmetric group
`TauCeti.permCoxeterSystem n` on `Equiv.Perm (Fin n)`:

1. **Parabolic index sets**: `PaperLib.Equiv.Perm.grassmannianSet n k` ($[n-1] \setminus \{k\}$)
   and `PaperLib.Equiv.Perm.confParabolicSet n k` ($[n-1] \setminus [k]$), with
   `PaperLib.Equiv.Perm.confParabolicSet_subset_grassmannianSet`.
2. **Grassmannian permutations and Gale dominance**: `PaperLib.Equiv.Perm.ofFinsetCard` constructs
   the canonical Grassmannian permutation `S_n^{(k)}` associated to a $k$-element subset
   `A : Finset (Fin n)` (`hA : A.card = k`), yielding the equivalence
   `PaperLib.Equiv.Perm.grassmannianEquivFinsetCard` and the Björner–Brenti Gale characterization
   `PaperLib.Equiv.Perm.bruhatLE_grassmannian_iff_galeLe`, together with the parabolic-quotient
   and descent-restricted strong Bruhat characterizations
   (`PaperLib.Equiv.Perm.bruhatLE_iff_forall_minimalCosetRep_grassmannianSet` and
   `PaperLib.Equiv.Perm.bruhatLE_iff_forall_isRightDescent_galeLe`), the configuration-space
   bijection `PaperLib.Equiv.Perm.confParabolicEquiv` and Bruhat characterization
   `PaperLib.Equiv.Perm.bruhatLE_confParabolic_iff`, and the lift of `grassmannianSet n k` to
   `confParabolicSet n k`.
3. **Gale maximality and matroid basis exchange** (Borovik–Gel'fand–White):
   `PaperLib.Finset.HasBasisExchange` (and equivalence with symmetric difference
   `symmDiff A {a, b} ∈ ℬ`), the equivalence
   `PaperLib.Equiv.Perm.isCoxeterMatroid_grassmannianSet_iff_basisExchange` proving that a family
   of equicardinal subsets gives a Coxeter matroid on `S_n^{(k)}` if and only if it is nonempty
   and satisfies basis exchange, and the Gale-interval basis-exchange theorem
   `PaperLib.Finset.hasBasisExchange_galeInterval`.

## Main declarations

- `PaperLib.Equiv.Perm.grassmannianSet`, `PaperLib.Equiv.Perm.confParabolicSet`,
  `PaperLib.Equiv.Perm.confParabolicSet_subset_grassmannianSet`.
- `PaperLib.Equiv.Perm.ofFinsetCard`,
  `PaperLib.Equiv.Perm.isMinimalCosetRep_grassmannianSet_ofFinsetCard`,
  `PaperLib.Equiv.Perm.prefixImage_ofFinsetCard`, `PaperLib.Equiv.Perm.ofFinsetCard_prefixImage`,
  `PaperLib.Equiv.Perm.prefixImage_minimalCosetRep_grassmannianSet`,
  `PaperLib.Equiv.Perm.grassmannianEquivFinsetCard`,
  `PaperLib.Equiv.Perm.bruhatLE_grassmannian_iff_galeLe`,
  `PaperLib.Equiv.Perm.bruhatLE_iff_forall_minimalCosetRep_grassmannianSet`,
  `PaperLib.Equiv.Perm.bruhatLE_iff_forall_isRightDescent_galeLe`,
  `PaperLib.Equiv.Perm.confParabolicEquiv`, `PaperLib.Equiv.Perm.bruhatLE_confParabolic_iff`,
  `PaperLib.Equiv.Perm.image_minimalCosetRep_confParabolicSet_underlyingFlagMatroid`.
- `PaperLib.Finset.HasBasisExchange`, `PaperLib.Finset.hasBasisExchange_iff_symmDiff`,
  `PaperLib.Equiv.Perm.isCoxeterMatroid_grassmannianSet_iff_basisExchange`,
  `PaperLib.Finset.hasBasisExchange_galeInterval`.

## References

- J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Cambridge University Press, 1990, `doi:10.1017/cbo9780511623646`.
- I. M. Gel'fand and V. V. Serganova, *Combinatorial geometries and torus strata on homogeneous
  compact manifolds*, Russian Mathematical Surveys 42 (1987), no. 2, 133–168,
  `doi:10.1070/rm1987v042n02abeh001308`.
- V. V. Deodhar, *Some characterizations of Bruhat ordering on a Coxeter group and determination
  of the relative Möbius function*, Inventiones Mathematicae 39 (1977), 187–198,
  `doi:10.1007/bf01390109`.
- A. V. Borovik, I. M. Gel'fand, and N. White, *Coxeter Matroids*, Progress in Mathematics 216,
  Birkhäuser, 2003, `doi:10.1007/978-1-4612-2066-4`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, 2005, `doi:10.1007/3-540-27596-7`.
-/

public section

open TauCeti PaperLib.GroupTheory.Perm

/-! ### Part 1: Parabolic Index Sets and Grassmannian / Configuration Bijections -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section ParabolicSets

/-- The maximal parabolic index set `grassmannianSet n k = {i : Fin (n - 1) | i.val + 1 ≠ k}`
corresponding to the Grassmannian quotient $S_n / (S_k \times S_{n-k})$. -/
def grassmannianSet (n k : ℕ) : Set (Fin (n - 1)) := {i | i.val + 1 ≠ k}

/-- Definitional unfolding of `PaperLib.Equiv.Perm.grassmannianSet`. -/
theorem grassmannianSet_def (n k : ℕ) :
    grassmannianSet n k = {i : Fin (n - 1) | i.val + 1 ≠ k} := (rfl)

/-- Membership characterization of `PaperLib.Equiv.Perm.grassmannianSet`. -/
@[simp, grind =]
theorem mem_grassmannianSet_iff {n k : ℕ} {i : Fin (n - 1)} :
    i ∈ grassmannianSet n k ↔ i.val + 1 ≠ k := Iff.rfl

/-- The parabolic index set `confParabolicSet n k = {i : Fin (n - 1) | k ≤ i.val}` corresponding
to the configuration-space quotient $S_n / S_{n-k}$. -/
def confParabolicSet (n k : ℕ) : Set (Fin (n - 1)) := {i | k ≤ i.val}

/-- Definitional unfolding of `PaperLib.Equiv.Perm.confParabolicSet`. -/
theorem confParabolicSet_def (n k : ℕ) :
    confParabolicSet n k = {i : Fin (n - 1) | k ≤ i.val} := (rfl)

/-- Membership characterization of `PaperLib.Equiv.Perm.confParabolicSet`. -/
@[simp, grind =]
theorem mem_confParabolicSet_iff {n k : ℕ} {i : Fin (n - 1)} :
    i ∈ confParabolicSet n k ↔ k ≤ i.val := Iff.rfl

/-- `confParabolicSet n k` is always contained in `grassmannianSet n k`. -/
theorem confParabolicSet_subset_grassmannianSet (n k : ℕ) :
    confParabolicSet n k ⊆ grassmannianSet n k := fun _ hi heq ↦ by
  rw [mem_confParabolicSet_iff] at hi
  omega

end ParabolicSets

section GrassmannianBijection

private lemma card_compl_of_card_eq {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k) :
    Aᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, hA]

private lemma card_add_compl {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k) :
    k ≤ n := by
  have := A.card_le_univ; simp only [Fintype.card_fin, hA] at this; exact this

private lemma card_compl_image_fin {n k : ℕ} {f : Fin k → Fin n}
    (hf : Function.Injective f) : (Finset.univ.image f)ᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin]

private def ofInjectiveFun {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (i : Fin n) : Fin n :=
  if hi : i.val < k then f ⟨i.val, hi⟩
  else (Finset.univ.image f)ᶜ.orderEmbOfFin (card_compl_image_fin hf)
    ⟨i.val - k, by have := i.isLt; omega⟩

private lemma ofInjectiveFun_lt {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    {i : Fin n} (hi : i.val < k) :
    ofInjectiveFun f hf i = f ⟨i.val, hi⟩ := dite_eq_left hi

private lemma ofInjectiveFun_ge {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    {i : Fin n} (hi : k ≤ i.val) :
    ofInjectiveFun f hf i =
      (Finset.univ.image f)ᶜ.orderEmbOfFin (card_compl_image_fin hf)
        ⟨i.val - k, by have := i.isLt; omega⟩ := dite_eq_right (not_lt.mpr hi)

private lemma ofInjectiveFun_injective {n k : ℕ} (f : Fin k → Fin n)
    (hf : Function.Injective f) : Function.Injective (ofInjectiveFun f hf) := by
  intro i j hij
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [ofInjectiveFun_lt f hf hi, ofInjectiveFun_lt f hf hj] at hij
    exact Fin.ext (by simpa using congrArg Fin.val (hf hij))
  · rw [ofInjectiveFun_lt f hf hi, ofInjectiveFun_ge f hf (not_lt.mp hj)] at hij
    have hm := Finset.orderEmbOfFin_mem (Finset.univ.image f)ᶜ (card_compl_image_fin hf)
      ⟨j.val - k, by have := j.isLt; omega⟩
    have hmem : f ⟨i.val, hi⟩ ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    exact absurd hmem (Finset.mem_compl.mp (hij ▸ hm))
  · rw [ofInjectiveFun_ge f hf (not_lt.mp hi), ofInjectiveFun_lt f hf hj] at hij
    have hm := Finset.orderEmbOfFin_mem (Finset.univ.image f)ᶜ (card_compl_image_fin hf)
      ⟨i.val - k, by have := i.isLt; omega⟩
    have hmem : f ⟨j.val, hj⟩ ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
    exact absurd hmem (Finset.mem_compl.mp (hij.symm ▸ hm))
  · rw [ofInjectiveFun_ge f hf (not_lt.mp hi), ofInjectiveFun_ge f hf (not_lt.mp hj)] at hij
    have hv := Fin.ext_iff.mp
      ((Finset.orderEmbOfFin (Finset.univ.image f)ᶜ (card_compl_image_fin hf)).injective hij)
    dsimp at hv; have := not_lt.mp hi; have := not_lt.mp hj; exact Fin.ext (by omega)

/-- The canonical Grassmannian permutation in `Equiv.Perm (Fin n)` associated to a $k$-element
subset `A : Finset (Fin n)`: it places the elements of `A` in ascending order in the first `k`
positions and the elements of `Aᶜ` in ascending order in the remaining `n - k` positions. -/
noncomputable def ofFinsetCard {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) :
    Perm (Fin n) :=
  Equiv.ofBijective (ofInjectiveFun (A.orderEmbOfFin hA) (A.orderEmbOfFin hA).injective)
    (Finite.injective_iff_bijective.mp
      (ofInjectiveFun_injective (A.orderEmbOfFin hA) (A.orderEmbOfFin hA).injective))

@[simp]
theorem ofFinsetCard_apply_lt {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) {i : Fin n}
    (hi : i.val < k) :
    ofFinsetCard A hA i = A.orderEmbOfFin hA ⟨i.val, hi⟩ :=
  ofInjectiveFun_lt (A.orderEmbOfFin hA) (A.orderEmbOfFin hA).injective hi

@[simp]
theorem ofFinsetCard_apply_ge {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) {i : Fin n}
    (hi : k ≤ i.val)
    (hc : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA]) :
    ofFinsetCard A hA i =
      Aᶜ.orderEmbOfFin hc ⟨i.val - k, by have := i.isLt; omega⟩ := by
  have himg : ∀ x, x ∈ A ↔ x ∈ Finset.univ.image (A.orderEmbOfFin hA) := fun x ↦ by
    rw [← Finset.mem_coe, ← Finset.mem_coe, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  simp only [ofFinsetCard, Equiv.ofBijective_apply]
  rw [ofInjectiveFun_ge (A.orderEmbOfFin hA) (A.orderEmbOfFin hA).injective hi]
  have heq := Finset.orderEmbOfFin_unique hc
    (f := (Finset.univ.image (A.orderEmbOfFin hA))ᶜ.orderEmbOfFin
      (card_compl_image_fin (A.orderEmbOfFin hA).injective))
    (fun j ↦ Finset.mem_compl.mpr fun ha ↦ Finset.mem_compl.mp
      (Finset.orderEmbOfFin_mem (Finset.univ.image (A.orderEmbOfFin hA))ᶜ
        (card_compl_image_fin (A.orderEmbOfFin hA).injective) j) ((himg _).mp ha))
    (Finset.orderEmbOfFin _ _).strictMono
  exact congrFun heq ⟨i.val - k, by have := i.isLt; omega⟩

/-- `PaperLib.Equiv.Perm.ofFinsetCard A hA` is a minimal coset representative for
`PaperLib.Equiv.Perm.grassmannianSet n k`. -/
theorem isMinimalCosetRep_grassmannianSet_ofFinsetCard {n k : ℕ} (A : Finset (Fin n))
    (hA : A.card = k) :
    (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) (ofFinsetCard A hA) := by
  rw [isMinimalCosetRep_permCoxeterSystem_iff]
  intro i hi
  rw [mem_grassmannianSet_iff] at hi
  by_cases hik : i.val + 1 < k
  · rw [ofFinsetCard_apply_lt A hA (Nat.lt_of_succ_lt hik),
      ofFinsetCard_apply_lt A hA hik]
    exact (A.orderEmbOfFin hA).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
  · have hki : k ≤ i.val := by omega
    rw [ofFinsetCard_apply_ge A hA hki, ofFinsetCard_apply_ge A hA (Nat.le_succ_of_le hki)]
    exact (Aᶜ.orderEmbOfFin (card_compl_of_card_eq hA)).strictMono
      (Fin.mk_lt_mk.mpr (by change i.val - k < i.val + 1 - k; omega))

/-- The $k$-prefix image of `PaperLib.Equiv.Perm.ofFinsetCard A hA` recovers `A`. -/
@[simp]
theorem prefixImage_ofFinsetCard {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) :
    Function.prefixImage (ofFinsetCard A hA : Fin n → Fin n) k = A := by
  ext a
  simp only [Function.mem_prefixImage]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [ofFinsetCard_apply_lt A hA hi]
    exact A.orderEmbOfFin_mem hA ⟨i.val, hi⟩
  · intro ha
    have hmem : a ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin]; exact ha
    obtain ⟨j, hj⟩ := hmem
    have hkn := card_add_compl hA
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, j.isLt, ?_⟩
    rw [ofFinsetCard_apply_lt A hA j.isLt]
    exact hj

private lemma strictMono_of_adj_lt {n : ℕ} {w : Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (hadj : ∀ t : ℕ, (ht : t + 1 < n) → i.val ≤ t → t < j.val →
      w ⟨t, Nat.lt_of_succ_lt ht⟩ < w ⟨t + 1, ht⟩) :
    w i < w j := by
  have hmono : ∀ d : ℕ, ∀ b : Fin n, b.val = i.val + d → b ≤ j → w i ≤ w b := by
    intro d
    induction d with
    | zero => intro b hb _; exact (congrArg w (Fin.ext (by omega))).le
    | succ d ih =>
      intro b hb hbj
      let c : Fin n := ⟨i.val + d, by have := b.isLt; omega⟩
      have hcb : w c < w b := by
        simpa [c, show (⟨i.val + d + 1, by have := b.isLt; omega⟩ : Fin n) = b from
          Fin.ext (by dsimp; omega)] using
          hadj (i.val + d) (by have := b.isLt; omega) (Nat.le_add_right _ _)
            (by have : b.val ≤ j.val := hbj; omega)
      exact (ih c rfl (Fin.le_def.mpr (by have : b.val ≤ j.val := hbj; dsimp [c]; omega))).trans
        hcb.le
  exact lt_of_le_of_ne
    (hmono (j.val - i.val) j (by have : i.val < j.val := hij; omega) le_rfl)
    (w.injective.ne hij.ne)

private lemma strictMono_on_lt_of_isMinimalCosetRep {n k : ℕ}
    {w : Perm (Fin n)} (hw : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) w)
    {i j : Fin n} (hj : j.val < k) (hij : i < j) : w i < w j :=
  strictMono_of_adj_lt hij fun t ht _ htj ↦
    isMinimalCosetRep_permCoxeterSystem_iff.mp hw ⟨t, by omega⟩
      (mem_grassmannianSet_iff.mpr (by dsimp; omega))

private lemma compl_strictMono_of_isMinimalCosetRep {n k : ℕ}
    {w : Perm (Fin n)} (hw : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) w)
    {i j : Fin n} (hi : k ≤ i.val) (hij : i < j) : w i < w j :=
  strictMono_of_adj_lt hij fun t ht hit _ ↦
    isMinimalCosetRep_permCoxeterSystem_iff.mp hw ⟨t, by omega⟩
      (mem_grassmannianSet_iff.mpr (by dsimp; omega))

/-- If `w` is a minimal coset representative for `grassmannianSet n k` and `k ≤ n`, then
`ofFinsetCard (Function.prefixImage w k) _` recovers `w`. -/
theorem ofFinsetCard_prefixImage {n k : ℕ} (hk : k ≤ n) {w : Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) w)
    (hcard : (Function.prefixImage (w : Fin n → Fin n) k).card = k := by
      rw [Function.card_prefixImage_of_injective w.injective, min_eq_left hk]) :
    ofFinsetCard (Function.prefixImage (w : Fin n → Fin n) k) hcard = w := by
  ext i
  by_cases hi : i.val < k
  · rw [ofFinsetCard_apply_lt _ hcard hi]
    let f : Fin k → Fin n := fun j ↦ w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
    have hf : StrictMono f := fun j₁ j₂ hj ↦
      strictMono_on_lt_of_isMinimalCosetRep hw j₂.isLt hj
    have hrange : ∀ j : Fin k, f j ∈ Function.prefixImage (w : Fin n → Fin n) k := fun j ↦
      Function.mem_prefixImage.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt, rfl⟩
    have heq := Finset.orderEmbOfFin_unique hcard hrange hf
    exact congrArg Fin.val (congrFun heq ⟨i.val, hi⟩).symm
  · have hki : k ≤ i.val := not_lt.mp hi
    rw [ofFinsetCard_apply_ge _ hcard hki (card_compl_of_card_eq hcard)]
    let g : Fin (n - k) → Fin n := fun j ↦ w ⟨k + j.val, by omega⟩
    have hg : StrictMono g := fun j₁ j₂ hj ↦
      compl_strictMono_of_isMinimalCosetRep hw (by dsimp; omega)
        (Fin.mk_lt_mk.mpr (by have : j₁.val < j₂.val := hj; omega))
    have hrange : ∀ j : Fin (n - k), g j ∈ (Function.prefixImage (w : Fin n → Fin n) k)ᶜ := by
      intro j
      rw [Finset.mem_compl, Function.mem_prefixImage]
      rintro ⟨x, hx, hxw⟩
      have := w.injective hxw
      have : x.val = k + j.val := congrArg Fin.val this
      omega
    have heq := Finset.orderEmbOfFin_unique (card_compl_of_card_eq hcard) hrange hg
    have hres := congrFun heq ⟨i.val - k, by have := i.isLt; omega⟩
    dsimp [g] at hres
    rw [← hres]
    exact congrArg Fin.val (congrArg w (Fin.ext (by change k + (i.val - k) = i.val; omega)))

/-- Projecting `w` onto `grassmannianSet n k` preserves the $k$-prefix image. -/
@[simp]
theorem prefixImage_minimalCosetRep_grassmannianSet {n k : ℕ} (w : Perm (Fin n)) :
    Function.prefixImage
        (((permCoxeterSystem n).minimalCosetRep (grassmannianSet n k) w : Perm (Fin n)) :
          Fin n → Fin n) k =
      Function.prefixImage (w : Fin n → Fin n) k := by
  set u := (permCoxeterSystem n).minimalCosetRep (grassmannianSet n k) w
  have hu_mem : u⁻¹ * w ∈ (permCoxeterSystem n).parabolic (grassmannianSet n k) := by
    simpa using inv_mem ((permCoxeterSystem n).inv_mul_minimalCosetRep_mem (grassmannianSet n k) w)
  have hparab : ∀ p ∈ (permCoxeterSystem n).parabolic (grassmannianSet n k),
      ∀ i : Fin n, i.val < k → (p i).val < k := by
    intro p hp
    obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_wordProd_eq_of_mem_parabolic hp
    induction ω with
    | nil => intro i hi; simpa using hi
    | cons j ω ih =>
      intro i hi
      rw [(permCoxeterSystem n).wordProd_cons, mul_apply]
      have hj : j ∈ grassmannianSet n k := hω j List.mem_cons_self
      rw [mem_grassmannianSet_iff] at hj
      have hsub := ih (fun a ha ↦ hω a (List.mem_cons_of_mem j ha))
        ((permCoxeterSystem n).wordProd_mem_parabolic fun a ha ↦ hω a (List.mem_cons_of_mem j ha))
        i hi
      set z := ((permCoxeterSystem n).wordProd ω) i
      change ((permCoxeterSystem n).simple j z).val < k
      rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [BraidGroup.val_strandSucc]
        have hst : (BraidGroup.strand j).val < k := by rw [← h1]; exact hsub
        rw [BraidGroup.val_strand] at hst; omega
      · rw [BraidGroup.val_strand]
        have hst : (BraidGroup.strandSucc j).val < k := by rw [← h2]; exact hsub
        rw [BraidGroup.val_strandSucc] at hst; omega
      · exact hsub
  ext a
  simp only [Function.mem_prefixImage]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(u⁻¹ * w)⁻¹ i, hparab _ (inv_mem hu_mem) i hi, ?_⟩
    rw [← mul_apply, mul_inv_rev, inv_inv, ← mul_assoc w w⁻¹, mul_inv_cancel, one_mul]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(u⁻¹ * w) i, hparab _ hu_mem i hi, ?_⟩
    rw [← mul_apply, mul_inv_cancel_left]

/-- Canonical bijection between minimal coset representatives `W^{grassmannianSet n k}` and
$k$-element subsets of `Fin n`, for `k ≤ n`. -/
noncomputable def grassmannianEquivFinsetCard {n k : ℕ} (hk : k ≤ n) :
    {w : Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) w} ≃
      {A : Finset (Fin n) // A.card = k} where
  toFun w := ⟨Function.prefixImage (w.1 : Fin n → Fin n) k,
    by rw [Function.card_prefixImage_of_injective w.1.injective, min_eq_left hk]⟩
  invFun A := ⟨ofFinsetCard A.1 A.2, isMinimalCosetRep_grassmannianSet_ofFinsetCard A.1 A.2⟩
  left_inv w := Subtype.ext (ofFinsetCard_prefixImage hk w.2
    (by rw [Function.card_prefixImage_of_injective w.1.injective, min_eq_left hk]))
  right_inv A := Subtype.ext (prefixImage_ofFinsetCard A.1 A.2)

@[simp]
theorem grassmannianEquivFinsetCard_apply {n k : ℕ} (hk : k ≤ n)
    (w : {w : Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) w}) :
    (grassmannianEquivFinsetCard hk w).1 = Function.prefixImage (w.1 : Fin n → Fin n) k := (rfl)

@[simp]
theorem grassmannianEquivFinsetCard_symm_apply {n k : ℕ} (hk : k ≤ n)
    (A : {A : Finset (Fin n) // A.card = k}) :
    ((grassmannianEquivFinsetCard hk).symm A).1 = ofFinsetCard A.1 A.2 := (rfl)

/-- **Gale characterization of Grassmannian Bruhat order** (Björner–Brenti): on Grassmannian
permutations in `W^{grassmannianSet n k}`, strong Bruhat order coincides with Gale dominance on
their $k$-element prefix sets. -/
theorem bruhatLE_grassmannian_iff_galeLe {n k : ℕ} {u v : Perm (Fin n)}
    (hu : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) u)
    (hv : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) v) :
    (permCoxeterSystem n).BruhatLE u v ↔
      (Function.prefixImage (u : Fin n → Fin n) k).GaleLe
        (Function.prefixImage (v : Fin n → Fin n) k) := by
  constructor
  · intro huv
    have htab := (bruhatLE_permCoxeterSystem_iff_wordTableauLe u v).mp huv
    rcases le_or_gt k n with hkn | hnk
    · exact htab k hkn
    · have huniv : ∀ w : Perm (Fin n),
          Function.prefixImage (w : Fin n → Fin n) k = Finset.univ := by
        intro w
        ext a
        simp only [Function.mem_prefixImage, Finset.mem_univ, iff_true]
        exact ⟨w⁻¹ a, lt_trans (w⁻¹ a).isLt hnk, by simp⟩
      rw [huniv u, huniv v]
  · intro hgale
    rw [bruhatLE_permCoxeterSystem_iff_wordTableauLe]
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | _
    · simp only [Function.prefixImage_zero]; exact Finset.GaleLe.refl _
    rcases le_or_gt k n with hkn | hnk
    · by_cases hjk : j ≤ k
      · rw [Finset.galeLe_iff_card_filter_ge]
        refine ⟨by rw [Function.card_prefixImage_of_injective u.injective,
          Function.card_prefixImage_of_injective v.injective], fun x ↦ ?_⟩
        have hcU : (Function.prefixImage (u : Fin n → Fin n) k).card = k := by
          rw [Function.card_prefixImage_of_injective u.injective, min_eq_left hkn]
        have hcV : (Function.prefixImage (v : Fin n → Fin n) k).card = k := by
          rw [Function.card_prefixImage_of_injective v.injective, min_eq_left hkn]
        have hu_emb : ∀ t : Fin k,
            (Function.prefixImage (u : Fin n → Fin n) k).orderEmbOfFin hcU t =
              u ⟨t.val, lt_of_lt_of_le t.isLt hkn⟩ := by
          intro t
          let fu : Fin k → Fin n := fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
          have heq := Finset.orderEmbOfFin_unique hcU (f := fu)
            (fun i ↦ Function.mem_prefixImage.mpr ⟨_, i.isLt, rfl⟩)
            (fun _ i₂ hi ↦ strictMono_on_lt_of_isMinimalCosetRep hu i₂.isLt hi)
          exact (congrFun heq t).symm
        have hv_emb : ∀ t : Fin k,
            (Function.prefixImage (v : Fin n → Fin n) k).orderEmbOfFin hcV t =
              v ⟨t.val, lt_of_lt_of_le t.isLt hkn⟩ := by
          intro t
          let fv : Fin k → Fin n := fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
          have heq := Finset.orderEmbOfFin_unique hcV (f := fv)
            (fun i ↦ Function.mem_prefixImage.mpr ⟨_, i.isLt, rfl⟩)
            (fun _ i₂ hi ↦ strictMono_on_lt_of_isMinimalCosetRep hv i₂.isLt hi)
          exact (congrFun heq t).symm
        have hlt_k : ∀ t : Fin k, u ⟨t.val, lt_of_lt_of_le t.isLt hkn⟩ ≤
            v ⟨t.val, lt_of_lt_of_le t.isLt hkn⟩ := by
          intro t
          have h := (Finset.galeLe_iff_orderEmbOfFin hcU hcV).mp hgale t
          rwa [hu_emb, hv_emb] at h
        have hbij : ∀ (w : Perm (Fin n)),
            ((Function.prefixImage (w : Fin n → Fin n) j).filter (x ≤ ·)).card =
              (Finset.univ.filter fun i : Fin j ↦
                x ≤ w ⟨i.val, lt_of_lt_of_le i.isLt hj⟩).card := by
          intro w
          let fj : Fin j → Fin n := fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hj⟩
          have hfj_inj : Function.Injective fj := fun i₁ i₂ heq ↦
            Fin.ext (by simpa using congrArg Fin.val (w.injective heq))
          have himg : (Function.prefixImage (w : Fin n → Fin n) j).filter (x ≤ ·) =
              (Finset.univ.filter fun i : Fin j ↦ x ≤ fj i).image fj := by
            ext y
            simp only [Finset.mem_filter, Function.mem_prefixImage, Finset.mem_image,
              Finset.mem_univ, true_and, fj]
            exact ⟨fun ⟨⟨a, ha, hwa⟩, hxy⟩ ↦ ⟨⟨a.val, ha⟩, hwa ▸ hxy, hwa⟩,
              fun ⟨i, hxi, hwi⟩ ↦ ⟨⟨⟨i.val, lt_of_lt_of_le i.isLt hj⟩, i.isLt, hwi⟩, hwi ▸ hxi⟩⟩
          rw [himg, Finset.card_image_of_injective _ hfj_inj]
        rw [hbij u, hbij v]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans (hlt_k ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩)
      · have hjk : k < j := not_le.mp hjk
        rw [Finset.galeLe_iff_card_filter_ge]
        refine ⟨by rw [Function.card_prefixImage_of_injective u.injective,
          Function.card_prefixImage_of_injective v.injective], fun x ↦ ?_⟩
        have hcUc : (Function.prefixImage (u : Fin n → Fin n) k)ᶜ.card = n - k := by
          rw [Finset.card_compl, Fintype.card_fin,
            Function.card_prefixImage_of_injective u.injective, min_eq_left hkn]
        have hcVc : (Function.prefixImage (v : Fin n → Fin n) k)ᶜ.card = n - k := by
          rw [Finset.card_compl, Fintype.card_fin,
            Function.card_prefixImage_of_injective v.injective, min_eq_left hkn]
        have hgale_compl : (Function.prefixImage (v : Fin n → Fin n) k)ᶜ.GaleLe
            (Function.prefixImage (u : Fin n → Fin n) k)ᶜ := by
          rw [Finset.galeLe_iff_card_filter_ge]
          refine ⟨by rw [hcUc, hcVc], fun y ↦ ?_⟩
          have hcomp : ∀ s : Finset (Fin n),
              (sᶜ.filter (y ≤ ·)).card + (s.filter (y ≤ ·)).card =
                (Finset.univ.filter fun a : Fin n ↦ y ≤ a).card := by
            intro s
            have h1 : sᶜ.filter (y ≤ ·) = (Finset.univ.filter fun a : Fin n ↦ y ≤ a) \
                (s.filter (y ≤ ·)) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff,
                Finset.mem_univ, true_and]; tauto
            have h2 : s.filter (y ≤ ·) ⊆ Finset.univ.filter fun a : Fin n ↦ y ≤ a :=
              fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
            rw [h1, Finset.card_sdiff_of_subset h2]
            have := Finset.card_le_card h2
            omega
          have hle := ((Finset.galeLe_iff_card_filter_ge _ _).mp hgale).2 y
          have hu_c := hcomp (Function.prefixImage (u : Fin n → Fin n) k)
          have hv_c := hcomp (Function.prefixImage (v : Fin n → Fin n) k)
          omega
        have hv_le_u : ∀ t : Fin (n - k),
            v ⟨k + t.val, by omega⟩ ≤ u ⟨k + t.val, by omega⟩ := by
          intro t
          let fv : Fin (n - k) → Fin n := fun s ↦ v ⟨k + s.val, by omega⟩
          let fu : Fin (n - k) → Fin n := fun s ↦ u ⟨k + s.val, by omega⟩
          have hv_emb :
              (Function.prefixImage (v : Fin n → Fin n) k)ᶜ.orderEmbOfFin hcVc t = fv t := by
            have heq := Finset.orderEmbOfFin_unique hcVc (f := fv) (fun s ↦ by
              rw [Finset.mem_compl, Function.mem_prefixImage]
              rintro ⟨a, ha, hwa⟩
              have := congrArg Fin.val (v.injective hwa)
              dsimp [fv] at this
              omega) (fun s₁ s₂ hs ↦ compl_strictMono_of_isMinimalCosetRep hv (by dsimp; omega)
                (Fin.mk_lt_mk.mpr (by have : s₁.val < s₂.val := hs; omega)))
            exact (congrFun heq t).symm
          have hu_emb :
              (Function.prefixImage (u : Fin n → Fin n) k)ᶜ.orderEmbOfFin hcUc t = fu t := by
            have heq := Finset.orderEmbOfFin_unique hcUc (f := fu) (fun s ↦ by
              rw [Finset.mem_compl, Function.mem_prefixImage]
              rintro ⟨a, ha, hwa⟩
              have := congrArg Fin.val (u.injective hwa)
              dsimp [fu] at this
              omega) (fun s₁ s₂ hs ↦ compl_strictMono_of_isMinimalCosetRep hu (by dsimp; omega)
                (Fin.mk_lt_mk.mpr (by have : s₁.val < s₂.val := hs; omega)))
            exact (congrFun heq t).symm
          have h := (Finset.galeLe_iff_orderEmbOfFin hcVc hcUc).mp hgale_compl t
          change fv t ≤ fu t
          rwa [← hv_emb, ← hu_emb]
        have htot : ∀ w : Perm (Fin n),
            ((Function.prefixImage (w : Fin n → Fin n) j).filter (x ≤ ·)).card +
              (Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ x ≤ w i).card =
              (Finset.univ.filter fun a : Fin n ↦ x ≤ a).card := by
          intro w
          let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < j ∧ x ≤ w i
          let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ x ≤ w i
          have h1 : (Function.prefixImage (w : Fin n → Fin n) j).filter (x ≤ ·) = S₁.image w := by
            ext y
            simp only [S₁, Finset.mem_filter, Function.mem_prefixImage, Finset.mem_image,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨i, hi, hwi⟩, hy⟩ ↦ ⟨i, ⟨hi, hwi ▸ hy⟩, hwi⟩,
              fun ⟨i, ⟨hi, hy⟩, hwi⟩ ↦ ⟨⟨i, hi, hwi⟩, hwi ▸ hy⟩⟩
          have huniv : S₁.image w ∪ S₂.image w = Finset.univ.filter fun a : Fin n ↦ x ≤ a := by
            ext a
            simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (⟨i, ⟨_, hxi⟩, rfl⟩ | ⟨i, ⟨_, hxi⟩, rfl⟩) <;> exact hxi
            · intro hxa
              by_cases hlt : (w⁻¹ a).val < j
              · exact Or.inl ⟨w⁻¹ a, ⟨hlt, by simpa using hxa⟩, by simp⟩
              · exact Or.inr ⟨w⁻¹ a, ⟨not_lt.mp hlt, by simpa using hxa⟩, by simp⟩
          have hdisj : _root_.Disjoint (S₁.image w) (S₂.image w) := by
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            obtain ⟨i₁, hi₁, h1eq⟩ := Finset.mem_image.mp ha1
            obtain ⟨i₂, hi₂, h2eq⟩ := Finset.mem_image.mp ha2
            obtain rfl : i₁ = i₂ := w.injective (h1eq.trans h2eq.symm)
            have hlt1 : i₁.val < j := (Finset.mem_filter.mp hi₁).2.1
            have hle2 : j ≤ i₁.val := (Finset.mem_filter.mp hi₂).2.1
            omega
          rw [h1, Finset.card_image_of_injective _ w.injective]
          have hc1 : S₁.card = (S₁.image w).card :=
            (Finset.card_image_of_injective _ w.injective).symm
          have hc2 : S₂.card = (S₂.image w).card :=
            (Finset.card_image_of_injective _ w.injective).symm
          change S₁.card + S₂.card = _
          rw [hc1, hc2, ← Finset.card_union_of_disjoint hdisj, huniv]
        have hge : (Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ x ≤ v i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ x ≤ u i).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hik : k ≤ i.val := hjk.le.trans hi.1
          have hle_vu := hv_le_u ⟨i.val - k, by have := i.isLt; omega⟩
          have heq_i : (⟨k + (i.val - k), by have := i.isLt; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq_i] at hle_vu
          exact ⟨hi.1, hi.2.trans hle_vu⟩
        have htu := htot u
        have htv := htot v
        omega
    · have hid_emb : ∀ i : Fin n, Finset.univ.orderEmbOfFin (Fintype.card_fin n) i = i :=
        fun i ↦ (congrFun (Finset.orderEmbOfFin_unique (Fintype.card_fin n)
          (fun _ ↦ Finset.mem_univ _) strictMono_id) i).symm
      have hu_emb : ∀ i : Fin n, u i = i := fun i ↦ by
        have hmono : StrictMono u := fun _ b hab ↦
          strictMono_on_lt_of_isMinimalCosetRep hu (lt_trans b.isLt hnk) hab
        have h1 := congrFun (Finset.orderEmbOfFin_unique (Fintype.card_fin n)
          (fun _ ↦ Finset.mem_univ _) hmono) i
        exact h1.trans (hid_emb i)
      have hv_emb : ∀ i : Fin n, v i = i := fun i ↦ by
        have hmono : StrictMono v := fun _ b hab ↦
          strictMono_on_lt_of_isMinimalCosetRep hv (lt_trans b.isLt hnk) hab
        have h1 := congrFun (Finset.orderEmbOfFin_unique (Fintype.card_fin n)
          (fun _ ↦ Finset.mem_univ _) hmono) i
        exact h1.trans (hid_emb i)
      have huv : u = v := Equiv.ext fun i ↦ (hu_emb i).trans (hv_emb i).symm
      subst huv
      exact Finset.GaleLe.refl _

/-- **Parabolic-quotient characterization of strong Bruhat order** (Björner–Brenti): $u \le v$ in
strong Bruhat order on `Equiv.Perm (Fin n)` if and only if for every $k \le n$ the Grassmannian
projections satisfy $u^{G_k} \le v^{G_k}$. -/
theorem bruhatLE_iff_forall_minimalCosetRep_grassmannianSet {n : ℕ} (u v : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ k : ℕ, k ≤ n →
        (permCoxeterSystem n).BruhatLE
          ((permCoxeterSystem n).minimalCosetRep (grassmannianSet n k) u)
          ((permCoxeterSystem n).minimalCosetRep (grassmannianSet n k) v) := by
  constructor
  · intro huv k _
    exact huv.minimalCosetRep (grassmannianSet n k)
  · intro h
    rw [bruhatLE_permCoxeterSystem_iff_wordTableauLe]
    intro k hk
    have hk' := (bruhatLE_grassmannian_iff_galeLe
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) u)
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) v)).mp (h k hk)
    simpa only [prefixImage_minimalCosetRep_grassmannianSet] using hk'

private lemma card_filter_prefixImage_eq_card_filter {n : ℕ} (w : Perm (Fin n)) (c : Fin n)
    (b : Fin n) :
    ((Function.prefixImage (w : Fin n → Fin n) (c.val + 1)).filter (b ≤ ·)).card =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i).card := by
  have heq : (Function.prefixImage (w : Fin n → Fin n) (c.val + 1)).filter (b ≤ ·) =
      (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i).image w := by
    ext y
    simp only [Finset.mem_filter, Function.mem_prefixImage, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.le_def]
    exact ⟨fun ⟨⟨i, hi, hwi⟩, hy⟩ ↦ ⟨i, ⟨Nat.lt_succ_iff.mp hi, hwi ▸ hy⟩, hwi⟩,
      fun ⟨i, ⟨hi, hy⟩, hwi⟩ ↦ ⟨⟨i, Nat.lt_succ_iff.mpr hi, hwi⟩, hwi ▸ hy⟩⟩
  rw [heq, Finset.card_image_of_injective _ w.injective]

/-- **Descent-restricted Gale characterization of strong Bruhat order** (Björner–Brenti): $u \le v$
in strong Bruhat order on `Equiv.Perm (Fin n)` if and only if
`(prefixImage u (i + 1)).GaleLe (prefixImage v (i + 1))` holds at every right descent `i` of `u`. -/
theorem bruhatLE_iff_forall_isRightDescent_galeLe {n : ℕ} (u v : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ i : Fin (n - 1), (permCoxeterSystem n).IsRightDescent u i →
        (Function.prefixImage (u : Fin n → Fin n) (i.val + 1)).GaleLe
          (Function.prefixImage (v : Fin n → Fin n) (i.val + 1)) := by
  constructor
  · intro huv i _
    exact (bruhatLE_permCoxeterSystem_iff_wordTableauLe u v).mp huv (i.val + 1) (by omega)
  · intro h
    rw [bruhatLE_permCoxeterSystem_iff_wordTableauLe,
      Function.wordTableauLe_iff_rank_le_of_injective u.injective v.injective]
    intro a b
    by_cases hau : b ≤ u a
    · suffices H2 : ∀ d : ℕ, ∀ c : Fin n, n - 1 - c.val = d → b ≤ u c →
          (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ u i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ v i).card from
        H2 (n - 1 - a.val) a rfl hau
      intro d
      induction d with
      | zero =>
        intro c hc _
        have hcn : c.val = n - 1 := by have := c.isLt; omega
        have hall : ∀ (w : Perm (Fin n)),
            (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i) =
              Finset.univ.filter fun i : Fin n ↦ b ≤ w i := fun w ↦ by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          have := i.isLt
          exact ⟨And.right, fun hbi ↦ ⟨by omega, hbi⟩⟩
        rw [hall u, hall v]
        have hcard : ∀ w : Perm (Fin n),
            (Finset.univ.filter fun i : Fin n ↦ b ≤ w i).card =
              (Finset.univ.filter fun x : Fin n ↦ b ≤ x).card := fun w ↦
          Finset.card_bij (fun i _ ↦ w i)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ heq ↦ w.injective heq)
            (fun x hx ↦ ⟨w⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
        rw [hcard u, hcard v]
      | succ d ih =>
        intro c hc hbc
        have hcn : c.val + 1 < n := by have := c.isLt; omega
        let idx : Fin (n - 1) := ⟨c.val, by omega⟩
        by_cases hdesc : (permCoxeterSystem n).IsRightDescent u idx
        · have hg := ((Finset.galeLe_iff_card_filter_ge _ _).mp (h idx hdesc)).2 b
          simpa only [idx, card_filter_prefixImage_eq_card_filter] using hg
        · have hlt : u c < u ⟨c.val + 1, hcn⟩ := by
            rw [isRightDescent_permCoxeterSystem_iff] at hdesc
            have hs1 : BraidGroup.strand idx = c := Fin.ext (BraidGroup.val_strand idx)
            have hs2 : BraidGroup.strandSucc idx = ⟨c.val + 1, hcn⟩ :=
              Fin.ext (BraidGroup.val_strandSucc idx)
            rw [hs1, hs2] at hdesc
            exact lt_of_le_of_ne (not_lt.mp hdesc) (u.injective.ne (by simp [Fin.ext_iff]))
          let c' : Fin n := ⟨c.val + 1, hcn⟩
          have hstep := ih c' (by dsimp [c']; omega) (hbc.trans hlt.le)
          have hsplit : ∀ w : Perm (Fin n),
              (Finset.univ.filter fun i : Fin n ↦ i ≤ c' ∧ b ≤ w i).card =
                (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i).card +
                  if b ≤ w c' then 1 else 0 := fun w ↦ by
            by_cases hbw : b ≤ w c'
            · have hset : (Finset.univ.filter fun i : Fin n ↦ i ≤ c' ∧ b ≤ w i) =
                  insert c' (Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i) := by
                ext i
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  Fin.le_def, Fin.ext_iff, c']
                constructor
                · intro ⟨hi, hbi⟩
                  rcases eq_or_lt_of_le hi with h | h
                  · exact Or.inl h
                  · exact Or.inr ⟨by omega, hbi⟩
                · rintro (h | ⟨hi, hbi⟩)
                  · have hic' : i = c' := Fin.ext h
                    exact ⟨by omega, hic' ▸ hbw⟩
                  · exact ⟨by omega, hbi⟩
              rw [hset, Finset.card_insert_of_notMem, ite_eq_left hbw]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, c']
              omega
            · have hset : (Finset.univ.filter fun i : Fin n ↦ i ≤ c' ∧ b ≤ w i) =
                  Finset.univ.filter fun i : Fin n ↦ i ≤ c ∧ b ≤ w i := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, c']
                constructor
                · rintro ⟨hi, hbi⟩
                  refine ⟨?_, hbi⟩
                  by_contra hnot
                  have hic : i = c' := Fin.ext (by dsimp [c']; omega)
                  exact hbw (hic ▸ hbi)
                · rintro ⟨hi, hbi⟩
                  exact ⟨by omega, hbi⟩
              rw [hset, ite_eq_right hbw, add_zero]
          rw [hsplit u, hsplit v, ite_eq_left (hbc.trans hlt.le)] at hstep
          split_ifs at hstep <;> omega
    · suffices H2 : ∀ c : ℕ, ∀ x : Fin n, x.val = c → ¬ b ≤ u x →
          (Finset.univ.filter fun i : Fin n ↦ i ≤ x ∧ b ≤ u i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i ≤ x ∧ b ≤ v i).card from
        H2 a.val a rfl hau
      intro c
      induction c with
      | zero =>
        intro x hx hbx
        have hemp : (Finset.univ.filter fun i : Fin n ↦ i ≤ x ∧ b ≤ u i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ⟨hi0, hbi⟩ ↦ by
            have hix : i = x := Fin.ext (by have : i.val ≤ x.val := hi0; omega)
            exact hbx (hix ▸ hbi)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      | succ c ih =>
        intro x hx hbx
        let x' : Fin n := ⟨c, by have := x.isLt; omega⟩
        let idx : Fin (n - 1) := ⟨c, by have := x.isLt; omega⟩
        have hu_eq : (Finset.univ.filter fun i : Fin n ↦ i ≤ x ∧ b ≤ u i) =
            Finset.univ.filter fun i : Fin n ↦ i ≤ x' ∧ b ≤ u i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, x', hx]
          constructor
          · rintro ⟨hi, hbi⟩
            refine ⟨?_, hbi⟩
            by_contra hnot
            have hix : i = x := Fin.ext (by omega)
            exact hbx (hix ▸ hbi)
          · rintro ⟨hi, hbi⟩
            exact ⟨by omega, hbi⟩
        have hv_le : (Finset.univ.filter fun i : Fin n ↦ i ≤ x' ∧ b ≤ v i).card ≤
            (Finset.univ.filter fun i : Fin n ↦ i ≤ x ∧ b ≤ v i).card :=
          Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, x', hx] at hi ⊢
            exact ⟨by omega, hi.2⟩
        rw [hu_eq]
        by_cases hdesc : (permCoxeterSystem n).IsRightDescent u idx
        · have hg := ((Finset.galeLe_iff_card_filter_ge _ _).mp (h idx hdesc)).2 b
          have hidx_eq : idx.val + 1 = x'.val + 1 := rfl
          rw [hidx_eq, card_filter_prefixImage_eq_card_filter,
            card_filter_prefixImage_eq_card_filter] at hg
          exact hg.trans hv_le
        · have hlt : u x' < u x := by
            rw [isRightDescent_permCoxeterSystem_iff] at hdesc
            have hs1 : BraidGroup.strand idx = x' := Fin.ext (BraidGroup.val_strand idx)
            have hs2 : BraidGroup.strandSucc idx = x := Fin.ext (by
              rw [BraidGroup.val_strandSucc]; dsimp [idx]; omega)
            rw [hs1, hs2] at hdesc
            exact lt_of_le_of_ne (not_lt.mp hdesc)
              (u.injective.ne (Fin.ext_iff.not.mpr (by dsimp [x']; omega)))
          exact (ih x' rfl (fun hle ↦ hbx (hle.trans hlt.le))).trans hv_le

end GrassmannianBijection

section ConfigurationSpace

private lemma confParabolic_strictMono {n k : ℕ} {w : Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (confParabolicSet n k) w)
    {i j : Fin n} (hi : k ≤ i.val) (hij : i < j) : w i < w j :=
  strictMono_of_adj_lt hij fun t ht hit _ ↦
    isMinimalCosetRep_permCoxeterSystem_iff.mp hw ⟨t, by omega⟩
      (mem_confParabolicSet_iff.mpr (hi.trans hit))

/-- Canonical bijection between minimal coset representatives `W^{confParabolicSet n k}` and
injective $k$-tuples `Fin k → Fin n` (`k ≤ n`). -/
noncomputable def confParabolicEquiv {n k : ℕ} (hk : k ≤ n) :
    {w : Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (confParabolicSet n k) w} ≃
      {f : Fin k → Fin n // Function.Injective f} where
  toFun w := ⟨fun j ↦ w.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
    fun j₁ j₂ hj ↦ Fin.ext (by simpa using congrArg Fin.val (w.1.injective hj))⟩
  invFun f :=
    ⟨Equiv.ofBijective (ofInjectiveFun f.1 f.2)
      (Finite.injective_iff_bijective.mp (ofInjectiveFun_injective f.1 f.2)), by
      rw [isMinimalCosetRep_permCoxeterSystem_iff]
      intro i hi
      rw [mem_confParabolicSet_iff] at hi
      have h1 : k ≤ (⟨i.val, by omega⟩ : Fin n).val := hi
      have h2 : k ≤ (⟨i.val + 1, by omega⟩ : Fin n).val := Nat.le_succ_of_le hi
      simp only [Equiv.ofBijective_apply]
      rw [ofInjectiveFun_ge f.1 f.2 h1, ofInjectiveFun_ge f.1 f.2 h2]
      refine (Finset.orderEmbOfFin (Finset.univ.image f.1)ᶜ (card_compl_image_fin f.2)).strictMono
        (Fin.mk_lt_mk.mpr ?_)
      change i.val - k < i.val + 1 - k
      omega⟩
  left_inv w := Subtype.ext <| Equiv.ext fun i ↦ by
    by_cases hi : i.val < k
    · simp [ofInjectiveFun_lt _ _ hi]
    · have hki : k ≤ i.val := not_lt.mp hi
      let f : Fin k → Fin n := fun j ↦ w.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      have hf_inj : Function.Injective f :=
        fun j₁ j₂ hj ↦ Fin.ext (by simpa using congrArg Fin.val (w.1.injective hj))
      simp only [Equiv.ofBijective_apply]
      rw [ofInjectiveFun_ge f hf_inj hki]
      let g : Fin (n - k) → Fin n := fun j ↦ w.1 ⟨k + j.val, by omega⟩
      have hg : StrictMono g := fun j₁ j₂ hj ↦
        confParabolic_strictMono w.2 (by dsimp; omega)
          (Fin.mk_lt_mk.mpr (by have : j₁.val < j₂.val := hj; omega))
      have hrange : ∀ j : Fin (n - k), g j ∈ (Finset.univ.image f)ᶜ := by
        intro j
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨a, -, ha⟩
        have hval := congrArg Fin.val (w.1.injective ha)
        dsimp at hval
        have := a.isLt
        omega
      have heq := Finset.orderEmbOfFin_unique (card_compl_image_fin hf_inj) hrange hg
      have hres := congrFun heq ⟨i.val - k, by have := i.isLt; omega⟩
      dsimp [g] at hres
      rw [← hres]
      exact congrArg w.1 (Fin.ext (by change k + (i.val - k) = i.val; omega))
  right_inv f := Subtype.ext <| funext fun j ↦ by
    simp only [Equiv.ofBijective_apply]
    exact ofInjectiveFun_lt f.1 f.2 (i := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) j.isLt

@[simp]
theorem confParabolicEquiv_apply {n k : ℕ} (hk : k ≤ n)
    (w : {w : Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (confParabolicSet n k) w})
    (j : Fin k) :
    (confParabolicEquiv hk w).1 j = w.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := (rfl)

@[simp]
theorem confParabolicEquiv_symm_apply_lt {n k : ℕ} (hk : k ≤ n)
    (f : {f : Fin k → Fin n // Function.Injective f}) {i : Fin n} (hi : i.val < k) :
    ((confParabolicEquiv hk).symm f).1 i = f.1 ⟨i.val, hi⟩ :=
  ofInjectiveFun_lt f.1 f.2 hi

/-- **Bruhat order on configuration space `W^{confParabolicSet n k}`**: if `u` is a minimal coset
representative for `confParabolicSet n k` (`k ≤ n`) and `v : Perm (Fin n)` is any permutation,
then `u ≤ v` in strong Bruhat order if and only if `prefixImage u i ≤_Gale prefixImage v i` for
all `1 ≤ i ≤ k`. -/
theorem bruhatLE_confParabolic_iff {n k : ℕ} (hk : k ≤ n) {u v : Perm (Fin n)}
    (hu : (permCoxeterSystem n).IsMinimalCosetRep (confParabolicSet n k) u) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        (Function.prefixImage (u : Fin n → Fin n) i).GaleLe
          (Function.prefixImage (v : Fin n → Fin n) i) := by
  rw [bruhatLE_iff_forall_isRightDescent_galeLe]
  constructor
  · intro h i _ hik
    have huv := (bruhatLE_iff_forall_isRightDescent_galeLe u v).mpr h
    exact (bruhatLE_permCoxeterSystem_iff_wordTableauLe u v).mp huv i (hik.trans hk)
  · intro h idx hidx
    by_cases hk_idx : idx.val + 1 ≤ k
    · exact h (idx.val + 1) (Nat.le_add_left 1 idx.val) hk_idx
    · exfalso
      have hk_le : k ≤ idx.val := by omega
      have hdesc := isRightDescent_permCoxeterSystem_iff.mp hidx
      rw [show BraidGroup.strand idx = ⟨idx.val, by omega⟩ from
          Fin.ext (BraidGroup.val_strand idx),
        show BraidGroup.strandSucc idx = ⟨idx.val + 1, by omega⟩ from
          Fin.ext (BraidGroup.val_strandSucc idx)] at hdesc
      exact (isMinimalCosetRep_permCoxeterSystem_iff.mp hu idx
        (mem_confParabolicSet_iff.mpr hk_le)).not_gt hdesc

/-- Lifting a subset `X ⊆ W^{grassmannianSet n k}` to its underlying flag matroid and projecting
onto `confParabolicSet n k` yields all permutations `x * σ` with `x ∈ X` and `σ` permuting the
first `k` coordinates. -/
theorem image_minimalCosetRep_confParabolicSet_underlyingFlagMatroid {n k : ℕ}
    (X : Set (Perm (Fin n)))
    (hmin : ∀ x ∈ X, (permCoxeterSystem n).IsMinimalCosetRep (grassmannianSet n k) x) :
    (permCoxeterSystem n).minimalCosetRep (confParabolicSet n k) ''
        PaperLib.CoxeterSystem.underlyingFlagMatroid (permCoxeterSystem n)
          (grassmannianSet n k) X =
      {y : Perm (Fin n) | ∃ x ∈ X, ∃ σ ∈ (permCoxeterSystem n).parabolic {i | i.val + 1 < k},
        y = x * σ} := by
  let I₁ : Set (Fin (n - 1)) := {i | i.val + 1 < k}
  let I₂ : Set (Fin (n - 1)) := confParabolicSet n k
  have hdisj : _root_.Disjoint I₁ I₂ := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
    change i.val + 1 < k at hi1
    rw [mem_confParabolicSet_iff] at hi2
    omega
  have hadj : ∀ i ∈ I₁, ∀ j ∈ I₂, ¬ (CoxeterMatrix.A (n - 1)).graph.Adj i j := by
    intro i hi1 j hi2 had
    change i.val + 1 < k at hi1
    rw [mem_confParabolicSet_iff] at hi2
    have had' : i ≠ j ∧ (CoxeterMatrix.A (n - 1)) i j ≠ 2 :=
      (CoxeterMatrix.graph_adj (CoxeterMatrix.A (n - 1))).mp had
    have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := Or.inl (by omega)
    exact had'.2 (coxeterMatrixA_eq_two h2)
  have hunion : grassmannianSet n k = I₁ ∪ I₂ := by
    ext i
    simp only [mem_grassmannianSet_iff, Set.mem_union, I₁, I₂, mem_confParabolicSet_iff]
    change i.val + 1 ≠ k ↔ i.val + 1 < k ∨ k ≤ i.val
    omega
  ext y
  simp only [Set.mem_image, PaperLib.CoxeterSystem.mem_underlyingFlagMatroid_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hxX, u, huG, rfl⟩, rfl⟩
    rw [hunion] at huG
    let e := (permCoxeterSystem n).parabolicDisjointMulEquiv hdisj hadj
    let p := e.symm ⟨u, huG⟩
    have hu_eq : u = p.1.1 * p.2.1 := by
      have hp := congrArg Subtype.val (e.apply_symm_apply ⟨u, huG⟩)
      simpa only [e, (permCoxeterSystem n).parabolicDisjointMulEquiv_apply] using hp.symm
    refine ⟨x, hxX, p.1.1, p.1.2, ?_⟩
    rw [hu_eq, ← mul_assoc]
    have hmin_xσ : (permCoxeterSystem n).IsMinimalCosetRep I₂ (x * p.1.1) :=
      (permCoxeterSystem n).isMinimalCosetRep_mul_of_subset
        (confParabolicSet_subset_grassmannianSet n k) (hmin x hxX)
        ((permCoxeterSystem n).parabolic_mono
          (by intro i hi; change i.val + 1 < k at hi; rw [mem_grassmannianSet_iff]; omega) p.1.2)
        ((permCoxeterSystem n).isMinimalCosetRep_of_mem_parabolic_disjoint hdisj p.1.2)
    exact ((permCoxeterSystem n).eq_minimalCosetRep_iff.mpr
      ⟨hmin_xσ, by simp [mul_assoc]⟩).symm
  · rintro ⟨x, hxX, σ, hσ, rfl⟩
    refine ⟨x * σ, ⟨x, hxX, σ, (permCoxeterSystem n).parabolic_mono
      (by intro i hi; change i.val + 1 < k at hi; rw [mem_grassmannianSet_iff]; omega) hσ, rfl⟩, ?_⟩
    have hmin_xσ : (permCoxeterSystem n).IsMinimalCosetRep I₂ (x * σ) :=
      (permCoxeterSystem n).isMinimalCosetRep_mul_of_subset
        (confParabolicSet_subset_grassmannianSet n k) (hmin x hxX)
        ((permCoxeterSystem n).parabolic_mono
          (by intro i hi; change i.val + 1 < k at hi; rw [mem_grassmannianSet_iff]; omega) hσ)
        ((permCoxeterSystem n).isMinimalCosetRep_of_mem_parabolic_disjoint hdisj hσ)
    exact hmin_xσ.minimalCosetRep_eq (permCoxeterSystem n)

end ConfigurationSpace

end PaperLib.Equiv.Perm

/-! ### Part 2: Basis Exchange and Borovik–Gel'fand–White Theorem 1.3.1 -/

namespace PaperLib.Finset

open _root_.Finset

section BasisExchange

variable {α : Type*} [DecidableEq α]

/-- The **basis exchange property** for a family `ℬ : Set (Finset α)`: for any `A, B ∈ ℬ` and
`a ∈ A \ B`, there exists `b ∈ B \ A` such that `insert b (A.erase a) ∈ ℬ`. -/
def HasBasisExchange (ℬ : Set (Finset α)) : Prop :=
  ∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ a ∈ A \ B, ∃ b ∈ B \ A, insert b (A.erase a) ∈ ℬ

/-- Definitional unfolding of `PaperLib.Finset.HasBasisExchange`. -/
theorem hasBasisExchange_def (ℬ : Set (Finset α)) :
    HasBasisExchange ℬ =
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ a ∈ A \ B, ∃ b ∈ B \ A, insert b (A.erase a) ∈ ℬ) := (rfl)

/-- Equivalence unfolding of `PaperLib.Finset.HasBasisExchange`. -/
theorem hasBasisExchange_iff {ℬ : Set (Finset α)} :
    HasBasisExchange ℬ ↔
      ∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ a ∈ A \ B, ∃ b ∈ B \ A, insert b (A.erase a) ∈ ℬ := Iff.rfl

private theorem insert_erase_eq_symmDiff {A : Finset α} {a b : α} (ha : a ∈ A) (hb : b ∉ A) :
    insert b (A.erase a) = symmDiff A {a, b} := by
  ext x
  simp only [mem_insert, mem_erase, mem_symmDiff, mem_singleton]
  by_cases hxa : x = a
  · subst hxa
    have hba : x ≠ b := fun h ↦ hb (h ▸ ha)
    simp [ha, hba]
  · by_cases hxb : x = b
    · subst hxb; simp [hb, hxa]
    · simp [hxa, hxb]

/-- Equivalent symmetric-difference formulation of `PaperLib.Finset.HasBasisExchange`:
`insert b (A.erase a)` equals `symmDiff A {a, b}` whenever `a ∈ A \ B` and `b ∈ B \ A`. -/
theorem hasBasisExchange_iff_symmDiff {ℬ : Set (Finset α)} :
    HasBasisExchange ℬ ↔
      ∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ a ∈ A \ B, ∃ b ∈ B \ A, symmDiff A {a, b} ∈ ℬ := by
  refine forall₅_congr fun A _ B _ a ↦ ?_
  refine forall_congr' fun ha ↦ ?_
  refine exists_congr fun b ↦ ?_
  refine and_congr_right fun hb ↦ ?_
  rw [insert_erase_eq_symmDiff (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).2]

private lemma card_filter_ge_insert_erase_eq {n : ℕ} {A : Finset (Fin n)} {a b x : Fin n}
    (haA : a ∈ A) (hbA : b ∉ A) (hxb : x ≤ b) (hxa : x ≤ a) :
    ((insert b (A.erase a)).filter (x ≤ ·)).card = (A.filter (x ≤ ·)).card := by
  rw [filter_insert, ite_eq_left hxb,
    card_insert_of_notMem (fun h ↦ hbA (mem_of_mem_erase (mem_filter.mp h).1)),
    filter_erase, card_erase_of_mem (mem_filter.mpr ⟨haA, hxa⟩)]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨a, mem_filter.mpr ⟨haA, hxa⟩⟩)

private lemma card_filter_ge_insert_erase_add_one {n : ℕ} {A : Finset (Fin n)} {a b x : Fin n}
    (hbA : b ∉ A) (hxb : x ≤ b) (hxa : ¬ x ≤ a) :
    ((insert b (A.erase a)).filter (x ≤ ·)).card = (A.filter (x ≤ ·)).card + 1 := by
  rw [filter_insert, ite_eq_left hxb,
    card_insert_of_notMem (fun h ↦ hbA (mem_of_mem_erase (mem_filter.mp h).1)),
    filter_erase, erase_eq_of_notMem (fun h ↦ hxa (mem_filter.mp h).2)]

private lemma card_filter_ge_insert_erase_sub_one {n : ℕ} {A : Finset (Fin n)} {a b x : Fin n}
    (haA : a ∈ A) (hxb : ¬ x ≤ b) (hxa : x ≤ a) :
    ((insert b (A.erase a)).filter (x ≤ ·)).card + 1 = (A.filter (x ≤ ·)).card := by
  rw [filter_insert, ite_eq_right hxb, filter_erase,
    card_erase_of_mem (mem_filter.mpr ⟨haA, hxa⟩)]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨a, mem_filter.mpr ⟨haA, hxa⟩⟩)

private lemma card_filter_ge_insert_erase_eq_of_not {n : ℕ} {A : Finset (Fin n)} {a b x : Fin n}
    (hxb : ¬ x ≤ b) (hxa : ¬ x ≤ a) :
    ((insert b (A.erase a)).filter (x ≤ ·)).card = (A.filter (x ≤ ·)).card := by
  rw [filter_insert, ite_eq_right hxb, filter_erase,
    erase_eq_of_notMem (fun h ↦ hxa (mem_filter.mp h).2)]

/-- Any Gale interval `{A : Finset (Fin n) | A.card = k ∧ L.GaleLe A ∧ A.GaleLe U}` satisfies the
basis exchange property. -/
theorem hasBasisExchange_galeInterval {n k : ℕ} (L U : Finset (Fin n)) :
    HasBasisExchange {A : Finset (Fin n) | A.card = k ∧ L.GaleLe A ∧ A.GaleLe U} := by
  rintro A ⟨hAcard, hLA, hAU⟩ B ⟨hBcard, hLB, hBU⟩ a ha
  obtain ⟨haA, haB⟩ := mem_sdiff.mp ha
  let SL := Finset.univ.filter fun x : Fin n ↦
    x ≤ a ∧ (A.filter (x ≤ ·)).card = (L.filter (x ≤ ·)).card
  let SU := Finset.univ.filter fun x : Fin n ↦
    a < x ∧ (A.filter (x ≤ ·)).card = (U.filter (x ≤ ·)).card
  let inLower : Fin n → Prop := fun b ↦ ∀ x ∈ SL, x ≤ b
  let inUpper : Fin n → Prop := fun b ↦ ∀ x ∈ SU, b < x
  have ha_low : inLower a := fun x hx ↦ (mem_filter.mp hx).2.1
  have ha_upp : inUpper a := fun x hx ↦ (mem_filter.mp hx).2.1
  have hwork : ∀ b ∈ B \ A, inLower b → inUpper b →
      insert b (A.erase a) ∈ {C : Finset (Fin n) | C.card = k ∧ L.GaleLe C ∧ C.GaleLe U} := by
    intro b hb hlow hupp
    obtain ⟨_, hbA⟩ := mem_sdiff.mp hb
    have hCcard : (insert b (A.erase a)).card = k := by
      rw [card_insert_of_notMem (fun h ↦ hbA (mem_of_mem_erase h)), card_erase_of_mem haA, hAcard]
      have : 0 < A.card := card_pos.mpr ⟨a, haA⟩
      omega
    have hLC : L.GaleLe (insert b (A.erase a)) := by
      rw [galeLe_iff_card_filter_ge]
      refine ⟨hLA.card_eq.trans (hAcard.trans hCcard.symm), fun x ↦ ?_⟩
      have hLAx := ((galeLe_iff_card_filter_ge _ _).mp hLA).2 x
      by_cases hxb : x ≤ b <;> by_cases hxa : x ≤ a
      · rwa [card_filter_ge_insert_erase_eq haA hbA hxb hxa]
      · rw [card_filter_ge_insert_erase_add_one hbA hxb hxa]; omega
      · have hcount := card_filter_ge_insert_erase_sub_one haA hxb hxa
        have hne : (A.filter (x ≤ ·)).card ≠ (L.filter (x ≤ ·)).card := fun heq ↦
          hxb (hlow x (mem_filter.mpr ⟨mem_univ _, hxa, heq⟩))
        omega
      · rwa [card_filter_ge_insert_erase_eq_of_not hxb hxa]
    have hCU : (insert b (A.erase a)).GaleLe U := by
      rw [galeLe_iff_card_filter_ge]
      refine ⟨hCcard.trans (hAcard.symm.trans hAU.card_eq), fun x ↦ ?_⟩
      have hAUx := ((galeLe_iff_card_filter_ge _ _).mp hAU).2 x
      by_cases hxb : x ≤ b <;> by_cases hxa : x ≤ a
      · rwa [card_filter_ge_insert_erase_eq haA hbA hxb hxa]
      · have hcount := card_filter_ge_insert_erase_add_one hbA hxb hxa
        have hne : (A.filter (x ≤ ·)).card ≠ (U.filter (x ≤ ·)).card := fun heq ↦
          (not_lt.mpr hxb) (hupp x (mem_filter.mpr ⟨mem_univ _, not_le.mp hxa, heq⟩))
        rw [hcount]; omega
      · have hcount := card_filter_ge_insert_erase_sub_one haA hxb hxa
        omega
      · rwa [card_filter_ge_insert_erase_eq_of_not hxb hxa]
    exact ⟨hCcard, hLC, hCU⟩
  classical
  let I := Finset.univ.filter fun y : Fin n ↦ inLower y ∧ inUpper y
  have haI : a ∈ I := mem_filter.mpr ⟨mem_univ _, ha_low, ha_upp⟩
  have hA_le_B : (A ∩ I).card ≤ (B ∩ I).card := by
    let pL : Fin n → Prop := fun y ↦ if hL : SL.Nonempty then SL.max' hL ≤ y else True
    let pU : Fin n → Prop := fun y ↦ if hU : SU.Nonempty then SU.min' hU ≤ y else False
    have h_id : ∀ s : Finset (Fin n),
        (s ∩ I).card + (s.filter pU).card = (s.filter pL).card := by
      intro s
      have hdisj : Disjoint (s ∩ I) (s.filter pU) := by
        rw [disjoint_left]
        intro y hy1 hy2
        dsimp [pU] at hy2
        by_cases hU : SU.Nonempty
        · have hyU := (mem_filter.mp hy2).2
          rw [dite_eq_left hU] at hyU
          exact ((mem_filter.mp (mem_inter.mp hy1).2).2.2 _ (min'_mem _ hU)).not_ge hyU
        · have hyU := (mem_filter.mp hy2).2
          rwa [dite_eq_right hU] at hyU
      have hunion : (s ∩ I) ∪ (s.filter pU) = s.filter pL := by
        ext y
        simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and, I, inLower, inUpper]
        have hpL_iff : pL y ↔ ∀ x ∈ SL, x ≤ y := by
          dsimp [pL]
          by_cases hL : SL.Nonempty
          · rw [dite_eq_left hL]
            exact ⟨fun hy x hx ↦ (le_max' _ x hx).trans hy, fun h ↦ h _ (max'_mem _ hL)⟩
          · rw [dite_eq_right hL]
            exact ⟨fun _ x hx ↦ absurd ⟨x, hx⟩ hL, fun _ ↦ trivial⟩
        have hpU_iff : pU y ↔ ∃ x ∈ SU, x ≤ y := by
          dsimp [pU]
          by_cases hU : SU.Nonempty
          · rw [dite_eq_left hU]
            exact ⟨fun hy ↦ ⟨SU.min' hU, min'_mem _ hU, hy⟩,
              fun ⟨x, hx, hxy⟩ ↦ (min'_le _ x hx).trans hxy⟩
          · rw [dite_eq_right hU]
            exact ⟨False.elim, fun ⟨x, hx, _⟩ ↦ hU ⟨x, hx⟩⟩
        rw [hpL_iff, hpU_iff]
        constructor
        · rintro (⟨hys, hl, _⟩ | ⟨hys, x, hx, hxy⟩)
          · exact ⟨hys, hl⟩
          · exact ⟨hys, fun z hz ↦
              ((mem_filter.mp hz).2.1.trans_lt (mem_filter.mp hx).2.1).le.trans hxy⟩
        · rintro ⟨hys, hl⟩
          by_cases hex : ∃ x ∈ SU, x ≤ y
          · exact Or.inr ⟨hys, hex⟩
          · exact Or.inl ⟨hys, hl, fun x hx ↦ lt_of_not_ge fun hxy ↦ hex ⟨x, hx, hxy⟩⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    have hlow_cmp : (A.filter pL).card ≤ (B.filter pL).card := by
      by_cases hL : SL.Nonempty
      · have heq : pL = (SL.max' hL ≤ ·) := funext fun _ ↦ dite_eq_left hL
        simp only [heq]
        rw [(mem_filter.mp (max'_mem _ hL)).2.2]
        exact ((galeLe_iff_card_filter_ge _ _).mp hLB).2 (SL.max' hL)
      · have heq : pL = fun _ ↦ True := funext fun _ ↦ dite_eq_right hL
        simp [heq, hAcard, hBcard]
    have hupp_cmp : (B.filter pU).card ≤ (A.filter pU).card := by
      by_cases hU : SU.Nonempty
      · have heq : pU = (SU.min' hU ≤ ·) := funext fun _ ↦ dite_eq_left hU
        simp only [heq]
        rw [(mem_filter.mp (min'_mem _ hU)).2.2]
        exact ((galeLe_iff_card_filter_ge _ _).mp hBU).2 (SU.min' hU)
      · have heq : pU = fun _ ↦ False := funext fun _ ↦ dite_eq_right hU
        simp [heq]
    have hA_id := h_id A
    have hB_id := h_id B
    omega
  have hex : ((B \ A) ∩ I).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : B ∩ I ⊆ A ∩ I := fun y hy ↦ by
      rw [mem_inter] at hy ⊢
      by_contra hyA
      have : y ∈ (B \ A) ∩ I := mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy.1, fun h ↦ hyA ⟨h, hy.2⟩⟩, hy.2⟩
      simp [hemp] at this
    have hssub : B ∩ I ⊂ A ∩ I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
      have : a ∈ B ∩ I := heq ▸ mem_inter.mpr ⟨haA, haI⟩
      exact haB (mem_inter.mp this).1⟩
    exact (card_lt_card hssub).not_ge hA_le_B
  obtain ⟨b, hb⟩ := hex
  rw [mem_inter, mem_filter] at hb
  exact ⟨b, hb.1, hwork b hb.1 hb.2.2.1 hb.2.2.2⟩

end BasisExchange

end PaperLib.Finset

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section BasisExchangeEquiv

private lemma prefixImage_mul_ofFinsetCard {n k : ℕ} (w : Perm (Fin n)) (A : Finset (Fin n))
    (hA : A.card = k) :
    Function.prefixImage ((w * ofFinsetCard A hA : Perm (Fin n)) : Fin n → Fin n) k =
      A.image w := by
  ext y
  simp only [Function.mem_prefixImage, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mul_apply, ofFinsetCard_apply_lt A hA hi]
    exact ⟨_, A.orderEmbOfFin_mem hA ⟨i.val, hi⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have ha_rng : a ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin]; exact ha
    obtain ⟨j, hj⟩ := ha_rng
    have hkn : k ≤ n := by
      have := A.card_le_univ; simp only [Fintype.card_fin, hA] at this; exact this
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, j.isLt, ?_⟩
    rw [mul_apply, ofFinsetCard_apply_lt A hA j.isLt]
    exact congrArg w hj

private lemma exists_perm_of_partition {n : ℕ} (T M : Finset (Fin n)) (hTM : _root_.Disjoint T M) :
    ∃ w : Perm (Fin n),
      (∀ x ∈ T, ∀ y ∉ T, w y < w x) ∧
      (∀ x ∈ M, ∀ y ∉ T ∪ M, w y < w x) := by
  classical
  let tier : Fin n → ℕ := fun x ↦ if x ∈ T then 2 else if x ∈ M then 1 else 0
  let score : Fin n → ℕ := fun x ↦ tier x * (n + 1) + x.val
  have hscore_lt : ∀ x y : Fin n, tier y < tier x → score y < score x := fun x y hlt ↦ by
    have := x.isLt; have := y.isLt; dsimp [score]; nlinarith
  have hscore_inj : Function.Injective score := fun x y hxy ↦ by
    rcases lt_trichotomy (tier x) (tier y) with hlt | htx | hgt
    · exact absurd hxy (hscore_lt y x hlt).ne
    · exact Fin.ext (by dsimp [score] at hxy; rw [htx] at hxy; omega)
    · exact absurd hxy.symm (hscore_lt x y hgt).ne
  let S : Finset ℕ := Finset.univ.image score
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hscore_inj, Finset.card_univ, Fintype.card_fin]
  let iso : Fin n ≃o S := S.orderIsoOfFin hScard
  let toS : Fin n ≃ S := Equiv.ofBijective
    (fun x ↦ ⟨score x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ hscore_inj (congrArg Subtype.val h), fun s ↦
      let ⟨x, _, hx⟩ := Finset.mem_image.mp s.2; ⟨x, Subtype.ext hx⟩⟩
  refine ⟨toS.trans iso.symm.toEquiv, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · change iso.symm (toS y) < iso.symm (toS x)
    rw [← iso.lt_iff_lt, iso.apply_symm_apply, iso.apply_symm_apply]
    refine hscore_lt x y ?_
    dsimp [tier]; rw [ite_eq_left hx, ite_eq_right hy]; split_ifs <;> omega
  · change iso.symm (toS y) < iso.symm (toS x)
    rw [← iso.lt_iff_lt, iso.apply_symm_apply, iso.apply_symm_apply]
    refine hscore_lt x y ?_
    simp only [Finset.mem_union, not_or] at hy
    have hxT : x ∉ T := Finset.disjoint_right.mp hTM hx
    dsimp [tier]; rw [ite_eq_right hxT, ite_eq_left hx, ite_eq_right hy.1, ite_eq_right hy.2]
    omega

private lemma card_filter_image_perm_ge {n : ℕ} (w : Perm (Fin n)) (S : Finset (Fin n))
    (t : Fin n) :
    ((S.image w).filter (t ≤ ·)).card = (S.filter (fun z ↦ t ≤ w z)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ w.injective]

private lemma basisExchange_of_isCoxeterMatroid_grassmannianSet {n k : ℕ}
    {ℬ : Set (Finset (Fin n))} (hℬ : ∀ A ∈ ℬ, A.card = k)
    (hX : PaperLib.CoxeterSystem.IsCoxeterMatroid (permCoxeterSystem n) (grassmannianSet n k)
      {w : Perm (Fin n) | ∃ A ∈ ℬ, ∃ hA : A.card = k, w = ofFinsetCard A hA}) :
    PaperLib.Finset.HasBasisExchange ℬ := by
  intro A hAB B hBB a ha
  obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha
  let T := A.erase a
  let M := B \ A
  have hTM : _root_.Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM ↦
    (Finset.mem_sdiff.mp hxM).2 (Finset.mem_of_mem_erase hxT)
  obtain ⟨w, hwT, hwTR⟩ := exists_perm_of_partition T M hTM
  obtain ⟨m, hmX, hm⟩ := hX.exists_max w
  obtain ⟨C, hCB, hCcard, rfl⟩ := hmX
  have hAC : (A.image w).GaleLe (C.image w) := by
    have hp := (bruhatLE_grassmannian_iff_galeLe
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)).mp
        (hm (ofFinsetCard A (hℬ A hAB)) ⟨A, hAB, hℬ A hAB, rfl⟩)
    rwa [prefixImage_minimalCosetRep_grassmannianSet, prefixImage_minimalCosetRep_grassmannianSet,
      prefixImage_mul_ofFinsetCard, prefixImage_mul_ofFinsetCard] at hp
  have hBC : (B.image w).GaleLe (C.image w) := by
    have hp := (bruhatLE_grassmannian_iff_galeLe
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)).mp
        (hm (ofFinsetCard B (hℬ B hBB)) ⟨B, hBB, hℬ B hBB, rfl⟩)
    rwa [prefixImage_minimalCosetRep_grassmannianSet, prefixImage_minimalCosetRep_grassmannianSet,
      prefixImage_mul_ofFinsetCard, prefixImage_mul_ofFinsetCard] at hp
  have hTC : T ⊆ C := by
    by_cases hTe : T.Nonempty
    · obtain ⟨x₀, hx₀T, hx₀_min⟩ := T.exists_min_image w hTe
      have hsubT : T ⊆ A.filter (fun z ↦ w x₀ ≤ w z) := fun z hz ↦
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz, hx₀_min z hz⟩
      have hsubC : C.filter (fun z ↦ w x₀ ≤ w z) ⊆ T := fun z hz ↦ by
        by_contra hzT
        exact (hwT x₀ hx₀T z hzT).not_ge (Finset.mem_filter.mp hz).2
      have hle := ((Finset.galeLe_iff_card_filter_ge _ _).mp hAC).2 (w x₀)
      rw [card_filter_image_perm_ge w A, card_filter_image_perm_ge w C] at hle
      have hcard_eq : (C.filter (fun z ↦ w x₀ ≤ w z)).card = T.card :=
        le_antisymm (Finset.card_le_card hsubC) ((Finset.card_le_card hsubT).trans hle)
      exact (Finset.eq_of_subset_of_card_le hsubC hcard_eq.ge) ▸ Finset.filter_subset _ C
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTe]
      exact Finset.empty_subset C
  have hposk : 0 < k := by rw [← hℬ A hAB]; exact Finset.card_pos.mpr ⟨a, haA⟩
  have hCT_pos : 0 < (C \ T).card := by
    rw [Finset.card_sdiff_of_subset hTC, hCcard, Finset.card_erase_of_mem haA, hℬ A hAB]
    omega
  obtain ⟨b, hbCT⟩ := Finset.card_pos.mp hCT_pos
  obtain ⟨hbC, hbT⟩ := Finset.mem_sdiff.mp hbCT
  have hC_eq : C = insert b T := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hbC, hTC⟩) ?_).symm
    rw [Finset.card_insert_of_notMem hbT, Finset.card_erase_of_mem haA, hℬ A hAB, hCcard]
    omega
  have hB_sub : B ⊆ T ∪ M := fun y hyB ↦ by
    by_cases hyA : y ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ haB (h ▸ hyB), hyA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩)
  have hbM : b ∈ M := by
    by_contra hbM
    have hbn : b ∉ T ∪ M := fun h ↦ (Finset.mem_union.mp h).elim hbT hbM
    have hBe : B.Nonempty := by
      have hMe : M.Nonempty := by
        by_contra hMe
        rw [Finset.not_nonempty_iff_eq_empty] at hMe
        have hBsubT : B ⊆ T := fun y hy ↦ (Finset.mem_union.mp (hB_sub hy)).elim id
          fun h ↦ by simp [hMe] at h
        have hc := Finset.card_le_card hBsubT
        rw [hℬ B hBB, Finset.card_erase_of_mem haA, hℬ A hAB] at hc
        omega
      obtain ⟨y, hy⟩ := hMe
      exact ⟨y, (Finset.mem_sdiff.mp hy).1⟩
    obtain ⟨y₀, hy₀B, hy₀_min⟩ := B.exists_min_image w hBe
    have hsubB : B ⊆ B.filter (fun z ↦ w y₀ ≤ w z) := fun z hz ↦
      Finset.mem_filter.mpr ⟨hz, hy₀_min z hz⟩
    have hle := ((Finset.galeLe_iff_card_filter_ge _ _).mp hBC).2 (w y₀)
    rw [card_filter_image_perm_ge w B, card_filter_image_perm_ge w C] at hle
    have hb_lt : w b < w y₀ := by
      rcases Finset.mem_union.mp (hB_sub hy₀B) with hy₀T | hy₀M
      · exact hwT y₀ hy₀T b hbT
      · exact hwTR y₀ hy₀M b hbn
    have hC_not_mem : b ∉ C.filter (fun z ↦ w y₀ ≤ w z) := fun h ↦
      hb_lt.not_ge (Finset.mem_filter.mp h).2
    have hC_sub_T : C.filter (fun z ↦ w y₀ ≤ w z) ⊆ T := fun z hz ↦ by
      have hzC := (Finset.mem_filter.mp hz).1
      rw [hC_eq, Finset.mem_insert] at hzC
      exact hzC.elim (fun h ↦ absurd (h ▸ hz) hC_not_mem) id
    have h1 := Finset.card_le_card hC_sub_T
    rw [Finset.card_erase_of_mem haA, hℬ A hAB] at h1
    have hcard_B : B.card ≤ (B.filter (fun z ↦ w y₀ ≤ w z)).card := Finset.card_le_card hsubB
    rw [hℬ B hBB] at hcard_B
    omega
  exact ⟨b, hbM, hC_eq ▸ hCB⟩

private lemma isCoxeterMatroid_grassmannianSet_of_basisExchange {n k : ℕ}
    {ℬ : Set (Finset (Fin n))} (hℬ : ∀ A ∈ ℬ, A.card = k)
    (hBne : ℬ.Nonempty) (hExch : PaperLib.Finset.HasBasisExchange ℬ) :
    PaperLib.CoxeterSystem.IsCoxeterMatroid (permCoxeterSystem n) (grassmannianSet n k)
      {w : Perm (Fin n) | ∃ A ∈ ℬ, ∃ hA : A.card = k, w = ofFinsetCard A hA} := by
  rw [PaperLib.CoxeterSystem.isCoxeterMatroid_iff_min (permCoxeterSystem n) (isLongest_revPerm n)]
  refine ⟨?_, ?_, fun w ↦ ?_⟩
  · obtain ⟨A, hAB⟩ := hBne
    exact ⟨ofFinsetCard A (hℬ A hAB), A, hAB, hℬ A hAB, rfl⟩
  · rintro w ⟨A, _, hA, rfl⟩
    exact isMinimalCosetRep_grassmannianSet_ofFinsetCard A hA
  · let IsBaseSet : Set (Fin n) → Prop := fun S ↦ ∃ A ∈ ℬ, (A : Set (Fin n)) = S
    have hexBase : ∃ S, IsBaseSet S := let ⟨A, hAB⟩ := hBne; ⟨A, A, hAB, rfl⟩
    have hexchProp : Matroid.ExchangeProperty IsBaseSet := by
      rintro S₁ S₂ ⟨A, hAB, rfl⟩ ⟨B, hBB, rfl⟩ x hx
      obtain ⟨b, hb, hinsert⟩ := hExch A hAB B hBB x (by simpa using hx)
      refine ⟨b, by simpa using hb, insert b (A.erase x), hinsert, ?_⟩
      ext y; simp
    let M := Matroid.ofIsBaseOfFinite
      (_root_.Set.finite_univ : (_root_.Set.univ : Set (Fin n)).Finite)
      IsBaseSet hexBase hexchProp (fun _ _ ↦ _root_.Set.subset_univ _)
    have hB_fin : ℬ.Finite :=
      ((Finset.univ : Finset (Fin n)).powerset.finite_toSet).subset fun A _ ↦
        Finset.mem_powerset.mpr (Finset.subset_univ A)
    let ℬfin : Finset (Finset (Fin n)) := hB_fin.toFinset
    have hBfin_ne : ℬfin.Nonempty := let ⟨A, hAB⟩ := hBne; ⟨A, hB_fin.mem_toFinset.mpr hAB⟩
    obtain ⟨M₀, hM₀_mem, hM₀_min⟩ := ℬfin.exists_min_image (fun A ↦ ∑ x ∈ A, (w x).val) hBfin_ne
    have hM₀B : M₀ ∈ ℬ := hB_fin.mem_toFinset.mp hM₀_mem
    refine ⟨ofFinsetCard M₀ (hℬ M₀ hM₀B), ⟨M₀, hM₀B, hℬ M₀ hM₀B, rfl⟩, ?_⟩
    rintro x ⟨B, hBB, hBcard, rfl⟩
    have hM₀_base : M.IsBase (M₀ : Set (Fin n)) := ⟨M₀, hM₀B, rfl⟩
    have hB_base : M.IsBase (B : Set (Fin n)) := ⟨B, hBB, rfl⟩
    let φ := hM₀_base.exchangeEquiv hB_base (_root_.Set.toFinite _)
    have hstep_le : ∀ a : ↑((M₀ : Set (Fin n)) \ (B : Set (Fin n))), w a.1 ≤ w (φ a).1 := by
      intro a
      have hbase_new := hM₀_base.isBase_insert_exchangeEquiv hB_base (_root_.Set.toFinite _) a
      rw [Matroid.ofIsBaseOfFinite_isBase] at hbase_new
      obtain ⟨C, hCB, hCeq⟩ := hbase_new
      have haM₀ : a.1 ∈ M₀ := a.2.1
      have hφB : (φ a).1 ∈ B \ M₀ := Finset.mem_sdiff.mpr ⟨(φ a).2.1, (φ a).2.2⟩
      have hC_eq : C = insert (φ a).1 (M₀.erase a.1) := by
        apply Finset.coe_injective
        rw [hCeq]
        ext y
        simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_sdiff, _root_.Set.mem_singleton_iff,
          Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hmin_le := hM₀_min C (hB_fin.mem_toFinset.mpr hCB)
      rw [hC_eq, Finset.sum_insert (fun h ↦ (Finset.mem_sdiff.mp hφB).2
        (Finset.mem_of_mem_erase h))] at hmin_le
      have hsum_add := Finset.sum_erase_add M₀ (fun x ↦ (w x).val) haM₀
      change w a.1 ≤ w (φ a).1
      rw [Fin.le_def]
      omega
    have hgale : (M₀.image w).GaleLe (B.image w) := by
      rw [Finset.galeLe_iff_card_filter_ge]
      refine ⟨by rw [Finset.card_image_of_injective _ w.injective,
        Finset.card_image_of_injective _ w.injective, hℬ M₀ hM₀B, hBcard], fun t ↦ ?_⟩
      rw [card_filter_image_perm_ge w M₀, card_filter_image_perm_ge w B]
      classical
      let g : Fin n → Fin n := fun z ↦
        if hz : z ∈ M₀ ∧ z ∉ B then (φ ⟨z, hz.1, hz.2⟩).1 else z
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
        dsimp [g]
        by_cases hzB : z ∈ B
        · rw [dite_eq_right (fun h ↦ h.2 hzB)]
          exact ⟨hzB, hz.2⟩
        · have hmem : z ∈ M₀ ∧ z ∉ B := ⟨hz.1, hzB⟩
          rw [dite_eq_left hmem]
          exact ⟨(φ ⟨z, hmem.1, hmem.2⟩).2.1, hz.2.trans (hstep_le ⟨z, hmem.1, hmem.2⟩)⟩
      · intro z₁ hz₁ z₂ hz₂ hgz
        rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
        dsimp [g] at hgz
        by_cases h1 : z₁ ∈ B <;> by_cases h2 : z₂ ∈ B
        · rwa [dite_eq_right (fun h ↦ h.2 h1), dite_eq_right (fun h ↦ h.2 h2)] at hgz
        · have hm2 : z₂ ∈ M₀ ∧ z₂ ∉ B := ⟨hz₂.1, h2⟩
          rw [dite_eq_right (fun h ↦ h.2 h1), dite_eq_left hm2] at hgz
          exact absurd (hgz ▸ hz₁.1) (φ ⟨z₂, hm2.1, hm2.2⟩).2.2
        · have hm1 : z₁ ∈ M₀ ∧ z₁ ∉ B := ⟨hz₁.1, h1⟩
          rw [dite_eq_left hm1, dite_eq_right (fun h ↦ h.2 h2)] at hgz
          exact absurd (hgz.symm ▸ hz₂.1) (φ ⟨z₁, hm1.1, hm1.2⟩).2.2
        · have hm1 : z₁ ∈ M₀ ∧ z₁ ∉ B := ⟨hz₁.1, h1⟩
          have hm2 : z₂ ∈ M₀ ∧ z₂ ∉ B := ⟨hz₂.1, h2⟩
          rw [dite_eq_left hm1, dite_eq_left hm2] at hgz
          exact congrArg Subtype.val (φ.injective (Subtype.ext hgz))
    rw [bruhatLE_grassmannian_iff_galeLe
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)
      ((permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep (grassmannianSet n k) _)]
    rwa [prefixImage_minimalCosetRep_grassmannianSet, prefixImage_minimalCosetRep_grassmannianSet,
      prefixImage_mul_ofFinsetCard, prefixImage_mul_ofFinsetCard]

/-- **Gale maximality and matroid basis exchange** (Borovik–Gel'fand–White): for a family
`ℬ : Set (Finset (Fin n))` of $k$-element subsets, its image in `W^{grassmannianSet n k}` is a
Coxeter matroid if and only if `ℬ` is nonempty and satisfies the basis exchange property
`PaperLib.Finset.HasBasisExchange ℬ`. -/
theorem isCoxeterMatroid_grassmannianSet_iff_basisExchange {n k : ℕ}
    (ℬ : Set (Finset (Fin n))) (hℬ : ∀ A ∈ ℬ, A.card = k) :
    PaperLib.CoxeterSystem.IsCoxeterMatroid (permCoxeterSystem n) (grassmannianSet n k)
        {w : Perm (Fin n) | ∃ A ∈ ℬ, ∃ hA : A.card = k, w = ofFinsetCard A hA} ↔
      ℬ.Nonempty ∧ PaperLib.Finset.HasBasisExchange ℬ := by
  constructor
  · intro hX
    obtain ⟨_, A, hAB, _, rfl⟩ := hX.nonempty
    exact ⟨⟨A, hAB⟩, basisExchange_of_isCoxeterMatroid_grassmannianSet hℬ hX⟩
  · rintro ⟨hBne, hExch⟩
    exact isCoxeterMatroid_grassmannianSet_of_basisExchange hℬ hBne hExch

private theorem isCoxeterMatroid_grassmannianSet_fin4_witness :
    let ℬ : Set (Finset (Fin 4)) := {A : Finset (Fin 4) | A.card = 2}
    PaperLib.CoxeterSystem.IsCoxeterMatroid (permCoxeterSystem 4) (grassmannianSet 4 2)
      {w : Perm (Fin 4) | ∃ A ∈ ℬ, ∃ hA : A.card = 2, w = ofFinsetCard A hA} := by
  intro ℬ
  rw [isCoxeterMatroid_grassmannianSet_iff_basisExchange ℬ (fun _ hA ↦ hA)]
  refine ⟨⟨{0, 1}, by decide⟩, ?_⟩
  have hinterval : ℬ = {A : Finset (Fin 4) |
      A.card = 2 ∧ ({0, 1} : Finset (Fin 4)).GaleLe A ∧ A.GaleLe ({2, 3} : Finset (Fin 4))} := by
    ext A
    simp only [_root_.Set.mem_ofPred_eq, ℬ]
    refine ⟨fun hA ↦ ⟨hA, ?_, ?_⟩, And.left⟩
    · rw [Finset.galeLe_iff_card_filter_ge]
      refine ⟨by rw [hA]; decide, ?_⟩
      revert A hA; decide
    · rw [Finset.galeLe_iff_card_filter_ge]
      refine ⟨by rw [hA]; decide, ?_⟩
      revert A hA; decide
  rw [hinterval]
  exact PaperLib.Finset.hasBasisExchange_galeInterval {0, 1} {2, 3}

private theorem not_isCoxeterMatroid_grassmannianSet_fin4_witness :
    let ℬ : Set (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    ¬ PaperLib.CoxeterSystem.IsCoxeterMatroid (permCoxeterSystem 4) (grassmannianSet 4 2)
      {w : Perm (Fin 4) | ∃ A ∈ ℬ, ∃ hA : A.card = 2, w = ofFinsetCard A hA} := by
  intro ℬ
  have hcard : ∀ A ∈ ℬ, A.card = 2 := by
    rintro A (rfl | rfl) <;> decide
  rw [isCoxeterMatroid_grassmannianSet_iff_basisExchange ℬ hcard]
  rintro ⟨_, hexch⟩
  obtain ⟨b, hb, hmem⟩ := hexch {0, 1} (Or.inl rfl) {2, 3} (Or.inr rfl) 0 (by decide)
  have hb_cases : b = 2 ∨ b = 3 := by
    revert b hb; decide
  rcases hb_cases with rfl | rfl
  · rcases hmem with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · rcases hmem with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)

end BasisExchangeEquiv

end PaperLib.Equiv.Perm
