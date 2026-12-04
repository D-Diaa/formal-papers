module

public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.QuasiSplitForm
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic

/-!
# Split Maximal Tori, Borelian Root Subgroups, and Cocharacter Sharpness

Explicit Bruhat-theoretic subgroups of the quasi-split unitary group
`quasiSplitUnitarySubgroup n σ hσ` of Witt rank `r = n / 2`, following Cartier (1979, §4.1) and
Goldberg (1994, §2).

## Main definitions and theorems

- `diagonalGL`, `diagonalGLHom`, `diagonalGL_mem_quasiSplitUnitarySubgroup_iff`,
  `diagonalGL_conj_single`: diagonal `GL_n(E)` units, unitary characterization, and single-entry
  matrix conjugation.
- `evenTorusDiagUnits`, `evenTorusHom`, `evenSplitTorusHom`, `oddTorusDiagUnits`, `oddTorusHom`,
  `oddSplitTorusHom`: injective embeddings of the maximal `E`-torus `(Eˣ)^r` (times `U_1(E)` when
  `n = 2r + 1`) and maximal `F`-split torus `A(F) ≅ (Fˣ)^r` into `U_J(n, E, σ)`.
- `leviRootHom`, `siegelRootHom`, `longRootHom`, `oddHeisenbergUnitary`,
  `longRootGL_mem_quasiSplitUnitarySubgroup_iff`: upper-triangular Borelian unipotent root
  subgroups for short Levi (`e_i - e_j`), short Siegel (`e_i + e_j`), long antidiagonal (`2 e_i`),
  and odd Heisenberg roots, together with torus conjugation `t * u * t⁻¹` root-character scaling.
- `upperUnitriangular2GL`, `upperUnitriangular2GL_mem_quasiSplitUnitary_iff`,
  `upperUnitriangular2GL_one_not_mem_gaussUnitary`: exact `2 × 2` trace-zero sharpness equivalence
  and `ℤ[i]` counterexample refuting membership at `x = 1`.
- `evenCocharEval`, `evenCocharEval_inert`, `evenCocharEval_ramified_skew`,
  `skew_uniformizer_parity_dichotomy`, `gaussRat_inert_vs_skew_cochar_witness`: inert (`σ ϖ = ϖ`)
  versus ramified skew (`σ ϖ_E = -ϖ_E`) uniformizer cocharacter sign formulas (`(-1)^m`), plus
  concrete `0`-axiom witnesses in `U_J(n, ℤ[i])` and `U_J(n, ℚ(i))` for `n = 1, 2, 3, 4`.
-/

@[expose] public section

open Matrix UnramifiedUnitarySatake.QuasiSplitForm

namespace UnramifiedUnitarySatake.SplitTorusUnipotent

/-! ### Part I: Split Maximal Tori in Even and Odd Dimensions -/

section SplitTori

/-- Diagonal `GL_n(E)` element built from a tuple of units `d : Fin n → Eˣ`. -/
def diagonalGL {n : ℕ} {E : Type*} [CommRing E] (d : Fin n → Eˣ) :
    Matrix.GeneralLinearGroup (Fin n) E where
  val := Matrix.diagonal (fun i => (d i : E))
  inv := Matrix.diagonal (fun i => ((d i)⁻¹ : Eˣ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => (d i : E) * (((d i)⁻¹ : Eˣ) : E)) = fun _ => (1 : E) :=
      funext fun i => (d i).mul_inv
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => (((d i)⁻¹ : Eˣ) : E) * (d i : E)) = fun _ => (1 : E) :=
      funext fun i => (d i).inv_mul
    rw [h, Matrix.diagonal_one]

/-- Underlying matrix of `diagonalGL d`. -/
@[simp] theorem val_diagonalGL {n : ℕ} {E : Type*} [CommRing E] (d : Fin n → Eˣ) :
    (diagonalGL d).val = Matrix.diagonal (fun i => (d i : E)) := rfl

/-- Inverse matrix of `diagonalGL d`. -/
@[simp] theorem val_inv_diagonalGL {n : ℕ} {E : Type*} [CommRing E] (d : Fin n → Eˣ) :
    ((diagonalGL d)⁻¹).val = Matrix.diagonal (fun i => (((d i)⁻¹ : Eˣ) : E)) := rfl

/-- Multiplicative homomorphism `(Fin n → Eˣ) →* GL_n(E)` embedding diagonal matrices. -/
def diagonalGLHom (n : ℕ) (E : Type*) [CommRing E] :
    (Fin n → Eˣ) →* Matrix.GeneralLinearGroup (Fin n) E where
  toFun := diagonalGL
  map_one' := Units.ext (by simp [diagonalGL, Matrix.diagonal_one])
  map_mul' a b := Units.ext (by
    change Matrix.diagonal (fun k => ((a k * b k : Eˣ) : E)) =
      Matrix.diagonal (fun k => (a k : E)) * Matrix.diagonal (fun k => (b k : E))
    rw [Matrix.diagonal_mul_diagonal]
    rfl)

variable {E : Type*} [CommRing E]

/-- Exact criterion for `diagonalGL d` to belong to `quasiSplitUnitarySubgroup n σ hσ`. -/
theorem diagonalGL_mem_quasiSplitUnitarySubgroup_iff {n : ℕ} (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) (d : Fin n → Eˣ) :
    diagonalGL d ∈ quasiSplitUnitarySubgroup n σ hσ ↔
      ∀ i : Fin n, σ (d (Fin.rev i) : E) * (d i : E) = 1 := by
  rw [mem_quasiSplitUnitarySubgroup, val_diagonalGL, conjTrans_diagonal]
  constructor
  · intro h i
    have hleft :
        (antidiagForm n E * Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E) *
          Matrix.diagonal (fun k => (d k : E)) = 1 := by
      calc
        (antidiagForm n E * Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E) *
            Matrix.diagonal (fun k => (d k : E)) =
          antidiagForm n E *
            (Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E *
              Matrix.diagonal (fun k => (d k : E))) := by simp [mul_assoc]
        _ = antidiagForm n E * antidiagForm n E := by rw [h]
        _ = 1 := antidiagForm_mul_self n E
    rw [antidiagForm_mul_diagonal_mul_antidiagForm, Matrix.diagonal_mul_diagonal] at hleft
    simpa using congrArg (fun M => M i i) hleft
  · intro hd
    have hdiag :
        (antidiagForm n E * Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E) *
          Matrix.diagonal (fun k => (d k : E)) = 1 := by
      rw [antidiagForm_mul_diagonal_mul_antidiagForm, Matrix.diagonal_mul_diagonal]
      have hfun : (fun i => σ (d (Fin.rev i) : E) * (d i : E)) = fun _ => (1 : E) :=
        funext hd
      rw [hfun, Matrix.diagonal_one]
    calc
      Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E *
          Matrix.diagonal (fun k => (d k : E)) =
        antidiagForm n E *
          ((antidiagForm n E * Matrix.diagonal (fun k => σ (d k : E)) * antidiagForm n E) *
            Matrix.diagonal (fun k => (d k : E))) := by
        simp [← mul_assoc, antidiagForm_mul_self]
      _ = antidiagForm n E := by rw [hdiag, mul_one]

/-- Conjugating `Matrix.single p q x` by `diagonalGL d` scales `x` by `d_p * d_q⁻¹`. -/
theorem diagonalGL_conj_single {n : ℕ} (d : Fin n → Eˣ) (p q : Fin n) (x : E) :
    (diagonalGL d).val * Matrix.single p q x * ((diagonalGL d)⁻¹).val =
      Matrix.single p q ((d p : E) * (((d q)⁻¹ : Eˣ) : E) * x) := by
  rw [val_diagonalGL, val_inv_diagonalGL]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨hip, hjq⟩
    subst hip
    subst hjq
    ring
  · ring

/-- Index reversal sends `i ≥ r` in `Fin (2 * r)` into `0 .. r - 1`. -/
lemma rev_val_lt_of_not_lt_even {r : ℕ} {i : Fin (2 * r)} (hi : ¬ i.val < r) :
    (Fin.rev i).val < r := by
  have hi_lt := i.isLt
  rw [Fin.val_rev]
  omega

/-- Underlying diagonal unit map on `Fin (2 * r)`. -/
def evenTorusDiagFn (r : ℕ) (σ : E ≃+* E) (a : Fin r → Eˣ) (i : Fin (2 * r)) : Eˣ :=
  if h : i.val < r then
    a ⟨i.val, h⟩
  else
    (unitConj σ (a ⟨(Fin.rev i).val, rev_val_lt_of_not_lt_even h⟩))⁻¹

/-- Diagonal unit tuple on `Fin (2 * r)` sending `k < r` to `a k` and `rev k` to `(σ (a k))⁻¹`. -/
def evenTorusDiagUnits (r : ℕ) (σ : E ≃+* E) :
    (Fin r → Eˣ) →* (Fin (2 * r) → Eˣ) where
  toFun := evenTorusDiagFn r σ
  map_one' := by
    funext i
    change evenTorusDiagFn r σ 1 i = 1
    unfold evenTorusDiagFn
    split_ifs
    · rfl
    · simp
  map_mul' a b := by
    funext i
    change evenTorusDiagFn r σ (a * b) i = evenTorusDiagFn r σ a i * evenTorusDiagFn r σ b i
    unfold evenTorusDiagFn
    split_ifs
    · rfl
    · rw [Pi.mul_apply, map_mul, mul_inv]

/-- Evaluation of `evenTorusDiagUnits` on `i.val < r`. -/
@[simp] theorem evenTorusDiagUnits_lt {r : ℕ} (σ : E ≃+* E) (a : Fin r → Eˣ)
    (i : Fin (2 * r)) (h : i.val < r) :
    evenTorusDiagUnits r σ a i = a ⟨i.val, h⟩ := by
  simp [evenTorusDiagUnits, evenTorusDiagFn, h]

/-- Evaluation of `evenTorusDiagUnits` at `Fin.rev i` when `i.val < r`. -/
@[simp] theorem evenTorusDiagUnits_rev_of_lt {r : ℕ} (σ : E ≃+* E) (a : Fin r → Eˣ)
    (i : Fin (2 * r)) (hi : i.val < r) :
    evenTorusDiagUnits r σ a (Fin.rev i) = (unitConj σ (a ⟨i.val, hi⟩))⁻¹ := by
  have hi_bound := i.isLt
  have hnot : ¬ (Fin.rev i).val < r := by
    rw [Fin.val_rev]
    omega
  change evenTorusDiagFn r σ a (Fin.rev i) = _
  unfold evenTorusDiagFn
  split_ifs
  congr 2
  ext
  simp [Fin.rev_rev]

/-- Even-rank maximal `E`-torus embedding `(Fin r → Eˣ) →* U_J(2r, E, σ)`. -/
def evenTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    (Fin r → Eˣ) →* quasiSplitUnitarySubgroup (2 * r) σ hσ where
  toFun a :=
    ⟨diagonalGL (evenTorusDiagUnits r σ a), by
      rw [diagonalGL_mem_quasiSplitUnitarySubgroup_iff]
      intro i
      by_cases h : i.val < r
      · rw [evenTorusDiagUnits_lt σ a i h, evenTorusDiagUnits_rev_of_lt σ a i h,
          coe_inv_unitConj, hσ]
        exact (a ⟨i.val, h⟩).inv_mul
      · have hrev : (Fin.rev i).val < r := rev_val_lt_of_not_lt_even h
        have hi_eq : evenTorusDiagUnits r σ a i =
            (unitConj σ (a ⟨(Fin.rev i).val, hrev⟩))⁻¹ := by
          simpa [Fin.rev_rev] using evenTorusDiagUnits_rev_of_lt σ a (Fin.rev i) hrev
        rw [evenTorusDiagUnits_lt σ a (Fin.rev i) hrev, hi_eq, coe_inv_unitConj, ← map_mul,
          (a ⟨(Fin.rev i).val, hrev⟩).mul_inv, map_one]⟩
  map_one' := Subtype.ext (by
    change diagonalGLHom (2 * r) E (evenTorusDiagUnits r σ 1) = 1
    rw [map_one, map_one])
  map_mul' a b := Subtype.ext (by
    change diagonalGLHom (2 * r) E (evenTorusDiagUnits r σ (a * b)) =
      diagonalGLHom (2 * r) E (evenTorusDiagUnits r σ a) *
        diagonalGLHom (2 * r) E (evenTorusDiagUnits r σ b)
    rw [map_mul, map_mul])

/-- Underlying `GL_{2r}(E)` element of `evenTorusHom`. -/
@[simp] theorem val_evenTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → Eˣ) :
    (evenTorusHom r σ hσ a).val = diagonalGL (evenTorusDiagUnits r σ a) := rfl

/-- `evenTorusHom` is injective. -/
theorem evenTorusHom_injective (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    Function.Injective (evenTorusHom r σ hσ) := by
  intro a b hab
  funext k
  ext
  let idx : Fin (2 * r) := ⟨k.val, by omega⟩
  have hk : idx.val < r := k.isLt
  have hmat := congrArg (fun M => M idx idx) (congrArg Units.val (congrArg Subtype.val hab))
  simpa [val_evenTorusHom, val_diagonalGL, evenTorusDiagUnits_lt σ _ idx hk] using hmat

/-- Even-rank maximal `F`-split torus embedding `A(F) ≅ (Fˣ)^r →* U_J(2r, E, σ)`. -/
def evenSplitTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    (Fin r → (fixedSubring σ)ˣ) →* quasiSplitUnitarySubgroup (2 * r) σ hσ where
  toFun a := evenTorusHom r σ hσ (fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (a k))
  map_one' := by
    have h1 : (fun k : Fin r =>
        Units.map (fixedSubring σ).subtype.toMonoidHom ((1 : Fin r → (fixedSubring σ)ˣ) k)) = 1 :=
      funext fun _ => map_one _
    rw [h1, map_one]
  map_mul' a b := by
    have hm : (fun k : Fin r =>
        Units.map (fixedSubring σ).subtype.toMonoidHom ((a * b) k)) =
      (fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (a k)) *
        (fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (b k)) :=
      funext fun k => map_mul _ (a k) (b k)
    rw [hm, map_mul]

/-- Application of `evenSplitTorusHom` unfolds to `evenTorusHom`. -/
@[simp] theorem evenSplitTorusHom_apply (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → (fixedSubring σ)ˣ) :
    evenSplitTorusHom r σ hσ a =
      evenTorusHom r σ hσ (fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (a k)) := rfl

/-- On `evenSplitTorusHom`, the `(rev k, rev k)` diagonal entry equals `(a k)⁻¹`. -/
theorem evenSplitTorusHom_rev_entry (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → (fixedSubring σ)ˣ) (k : Fin r) :
    let idx : Fin (2 * r) := Fin.rev ⟨k.val, by omega⟩
    (evenSplitTorusHom r σ hσ a).val.val idx idx = (((a k)⁻¹ : (fixedSubring σ)ˣ) : E) := by
  intro idx
  have hk : (⟨k.val, by omega⟩ : Fin (2 * r)).val < r := k.isLt
  have hinv_mem : (((a k)⁻¹ : (fixedSubring σ)ˣ) : E) ∈ fixedSubring σ := ((a k)⁻¹).val.prop
  simp only [evenSplitTorusHom_apply, val_evenTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
    idx, evenTorusDiagUnits_rev_of_lt _ _ _ hk, coe_inv_unitConj]
  exact mem_fixedSubring σ _ |>.mp hinv_mem

/-- `evenSplitTorusHom` is injective. -/
theorem evenSplitTorusHom_injective (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    Function.Injective (evenSplitTorusHom r σ hσ) := by
  intro a b hab
  have heq := evenTorusHom_injective r σ hσ hab
  funext k
  ext
  exact congrArg Units.val (congrFun heq k)

/-- Index reversal sends `i > r` in `Fin (2 * r + 1)` into `0 .. r - 1`. -/
lemma rev_val_lt_of_gt_odd {r : ℕ} {i : Fin (2 * r + 1)} (hi : r < i.val) :
    (Fin.rev i).val < r := by
  have hi_lt := i.isLt
  rw [Fin.val_rev]
  omega

/-- Underlying diagonal unit map on `Fin (2 * r + 1)`. -/
def oddTorusDiagFn (r : ℕ) (σ : E ≃+* E) (p : (Fin r → Eˣ) × normOneUnits σ)
    (i : Fin (2 * r + 1)) : Eˣ :=
  if hlt : i.val < r then
    p.1 ⟨i.val, hlt⟩
  else if _ : i.val = r then
    p.2.val
  else
    (unitConj σ (p.1 ⟨(Fin.rev i).val, rev_val_lt_of_gt_odd (by omega)⟩))⁻¹

/-- Diagonal unit tuple on `Fin (2 * r + 1)` placing `a k` at `k < r`, `u ∈ U_1(E)` at `r`,
and `(σ (a k))⁻¹` at `rev k`. -/
def oddTorusDiagUnits (r : ℕ) (σ : E ≃+* E) :
    ((Fin r → Eˣ) × normOneUnits σ) →* (Fin (2 * r + 1) → Eˣ) where
  toFun := oddTorusDiagFn r σ
  map_one' := by
    funext i
    change oddTorusDiagFn r σ 1 i = 1
    unfold oddTorusDiagFn
    split_ifs
    · rfl
    · rfl
    · simp
  map_mul' p q := by
    funext i
    change oddTorusDiagFn r σ (p * q) i = oddTorusDiagFn r σ p i * oddTorusDiagFn r σ q i
    unfold oddTorusDiagFn
    split_ifs
    · rfl
    · rfl
    · rw [Prod.fst_mul, Pi.mul_apply, map_mul, mul_inv]

/-- Evaluation of `oddTorusDiagUnits` on `i.val < r`. -/
@[simp] theorem oddTorusDiagUnits_lt {r : ℕ} (σ : E ≃+* E) (p : (Fin r → Eˣ) × normOneUnits σ)
    (i : Fin (2 * r + 1)) (h : i.val < r) :
    oddTorusDiagUnits r σ p i = p.1 ⟨i.val, h⟩ := by
  simp [oddTorusDiagUnits, oddTorusDiagFn, h]

/-- Evaluation of `oddTorusDiagUnits` at the middle index `r`. -/
@[simp] theorem oddTorusDiagUnits_mid {r : ℕ} (σ : E ≃+* E)
    (p : (Fin r → Eˣ) × normOneUnits σ) :
    oddTorusDiagUnits r σ p ⟨r, by omega⟩ = p.2.val := by
  simp [oddTorusDiagUnits, oddTorusDiagFn]

/-- Evaluation of `oddTorusDiagUnits` at `Fin.rev i` when `i.val < r`. -/
@[simp] theorem oddTorusDiagUnits_rev_of_lt {r : ℕ} (σ : E ≃+* E)
    (p : (Fin r → Eˣ) × normOneUnits σ) (i : Fin (2 * r + 1)) (hi : i.val < r) :
    oddTorusDiagUnits r σ p (Fin.rev i) = (unitConj σ (p.1 ⟨i.val, hi⟩))⁻¹ := by
  have hi_bound := i.isLt
  have hnot_lt : ¬ (Fin.rev i).val < r := by
    rw [Fin.val_rev]
    omega
  have hnot_eq : (Fin.rev i).val ≠ r := by
    rw [Fin.val_rev]
    omega
  change oddTorusDiagFn r σ p (Fin.rev i) = _
  unfold oddTorusDiagFn
  split_ifs
  congr 2
  ext
  simp [Fin.rev_rev]

/-- Odd-rank maximal torus embedding `((Fin r → Eˣ) × normOneUnits σ) →* U_J(2r+1, E, σ)`. -/
def oddTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    ((Fin r → Eˣ) × normOneUnits σ) →* quasiSplitUnitarySubgroup (2 * r + 1) σ hσ where
  toFun p :=
    ⟨diagonalGL (oddTorusDiagUnits r σ p), by
      rw [diagonalGL_mem_quasiSplitUnitarySubgroup_iff]
      intro i
      rcases lt_trichotomy i.val r with hlt | heq | hgt
      · rw [oddTorusDiagUnits_lt σ p i hlt, oddTorusDiagUnits_rev_of_lt σ p i hlt,
          coe_inv_unitConj, hσ]
        exact (p.1 ⟨i.val, hlt⟩).inv_mul
      · have hi : i = ⟨r, by omega⟩ := Fin.ext heq
        have hrev_mid : Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
          ext
          rw [Fin.val_rev]
          omega
        rw [hi, hrev_mid, oddTorusDiagUnits_mid]
        exact p.2.prop
      · have hrev : (Fin.rev i).val < r := rev_val_lt_of_gt_odd hgt
        have hi_eq : oddTorusDiagUnits r σ p i =
            (unitConj σ (p.1 ⟨(Fin.rev i).val, hrev⟩))⁻¹ := by
          simpa [Fin.rev_rev] using oddTorusDiagUnits_rev_of_lt σ p (Fin.rev i) hrev
        rw [oddTorusDiagUnits_lt σ p (Fin.rev i) hrev, hi_eq, coe_inv_unitConj, ← map_mul,
          (p.1 ⟨(Fin.rev i).val, hrev⟩).mul_inv, map_one]⟩
  map_one' := Subtype.ext (by
    change diagonalGLHom (2 * r + 1) E (oddTorusDiagUnits r σ 1) = 1
    rw [map_one, map_one])
  map_mul' p q := Subtype.ext (by
    change diagonalGLHom (2 * r + 1) E (oddTorusDiagUnits r σ (p * q)) =
      diagonalGLHom (2 * r + 1) E (oddTorusDiagUnits r σ p) *
        diagonalGLHom (2 * r + 1) E (oddTorusDiagUnits r σ q)
    rw [map_mul, map_mul])

/-- Underlying `GL_{2r+1}(E)` element of `oddTorusHom`. -/
@[simp] theorem val_oddTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (p : (Fin r → Eˣ) × normOneUnits σ) :
    (oddTorusHom r σ hσ p).val = diagonalGL (oddTorusDiagUnits r σ p) := rfl

/-- `oddTorusHom` is injective. -/
theorem oddTorusHom_injective (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    Function.Injective (oddTorusHom r σ hσ) := by
  intro p q hpq
  have hmat := congrArg Units.val (congrArg Subtype.val hpq)
  refine Prod.ext ?_ ?_
  · funext k
    ext
    let idx : Fin (2 * r + 1) := ⟨k.val, by omega⟩
    have hk : idx.val < r := k.isLt
    simpa [val_oddTorusHom, val_diagonalGL, oddTorusDiagUnits_lt σ _ idx hk] using
      congrArg (fun M => M idx idx) hmat
  · ext
    let mid : Fin (2 * r + 1) := ⟨r, by omega⟩
    simpa [val_oddTorusHom, val_diagonalGL, mid, oddTorusDiagUnits_mid] using
      congrArg (fun M => M mid mid) hmat

/-- Odd-rank `F`-split torus embedding `A(F) ≅ (Fˣ)^r →* U_J(2r+1, E, σ)` with `1` at `r`. -/
def oddSplitTorusHom (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    (Fin r → (fixedSubring σ)ˣ) →* quasiSplitUnitarySubgroup (2 * r + 1) σ hσ where
  toFun a := oddTorusHom r σ hσ
    (fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (a k), 1)
  map_one' := by
    have h1 : (fun k : Fin r =>
        Units.map (fixedSubring σ).subtype.toMonoidHom ((1 : Fin r → (fixedSubring σ)ˣ) k)) = 1 :=
      funext fun _ => map_one _
    rw [h1]
    exact map_one (oddTorusHom r σ hσ)
  map_mul' a b := by
    have hm : ((fun k : Fin r => Units.map (fixedSubring σ).subtype.toMonoidHom ((a * b) k)),
        (1 : normOneUnits σ)) =
      ((fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (a k)), 1) *
        ((fun k => Units.map (fixedSubring σ).subtype.toMonoidHom (b k)), 1) :=
      Prod.ext (funext fun k => map_mul _ (a k) (b k)) (mul_one 1).symm
    rw [hm, map_mul]

/-- `oddSplitTorusHom` is injective. -/
theorem oddSplitTorusHom_injective (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    Function.Injective (oddSplitTorusHom r σ hσ) := by
  intro a b hab
  have hfst := congrArg Prod.fst (oddTorusHom_injective r σ hσ hab)
  funext k
  ext
  exact congrArg Units.val (congrFun hfst k)

end SplitTori

/-! ### Part II: Borelian Unipotent Root Subgroups and Torus Conjugation Scaling -/

section RootSubgroups

variable {E : Type*} [CommRing E]

private lemma rev_ne_of_lt_half {n : ℕ} {a b : Fin n} (ha : a.val < n / 2)
    (hb : b.val < n / 2) : Fin.rev a ≠ b := by
  intro h
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hv := congrArg Fin.val h
  rw [Fin.val_rev] at hv
  omega

/-- Short Levi root matrix `I + x E_{i, j} - σ(x) E_{rev(j), rev(i)}` for `i < j < n / 2`. -/
def leviRootMat (n : ℕ) (σ : E ≃+* E) (i j : Fin n) (x : E) : Matrix (Fin n) (Fin n) E :=
  1 + Matrix.single i j x - Matrix.single (Fin.rev j) (Fin.rev i) (σ x)

/-- Upper-triangularity of `leviRootMat n σ i j x` when `i < j < n / 2`. -/
theorem leviRootMat_eq_zero_of_gt {n : ℕ} (σ : E ≃+* E) {i j : Fin n}
    (hij : i.val < j.val) (hj : j.val < n / 2) (x : E) {p q : Fin n} (hpq : q.val < p.val) :
    leviRootMat n σ i j x p q = 0 := by
  have hp_ne_q : p ≠ q := fun h => Nat.lt_irrefl q.val (h ▸ hpq)
  have h1 : ¬ (i = p ∧ j = q) := by
    rintro ⟨rfl, rfl⟩
    omega
  have h2 : ¬ (Fin.rev j = p ∧ Fin.rev i = q) := by
    rintro ⟨rfl, rfl⟩
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have _ := hj
    rw [Fin.val_rev, Fin.val_rev] at hpq
    omega
  simp [leviRootMat, hp_ne_q, h1, h2]

/-- Additivity-to-multiplication law for `leviRootMat` when `i < j < n / 2`. -/
theorem leviRootMat_mul {n : ℕ} (σ : E ≃+* E) {i j : Fin n}
    (hij : i.val < j.val) (hj : j.val < n / 2) (x y : E) :
    leviRootMat n σ i j x * leviRootMat n σ i j y = leviRootMat n σ i j (x + y) := by
  let A := fun z : E => Matrix.single i j z - Matrix.single (Fin.rev j) (Fin.rev i) (σ z)
  have hi : i.val < n / 2 := Nat.lt_trans hij hj
  have hji : j ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hij)
  have hrev_ij : Fin.rev i ≠ Fin.rev j := fun h => hji (Fin.rev_injective h).symm
  have hA_mul : A x * A y = 0 := by
    dsimp only [A]
    rw [sub_mul, mul_sub, mul_sub,
      Matrix.single_mul_single_of_ne (h := hji),
      Matrix.single_mul_single_of_ne (h := (rev_ne_of_lt_half hj hj).symm),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi hi),
      Matrix.single_mul_single_of_ne (h := hrev_ij)]
    simp
  have hlin : A x + A y = A (x + y) := by
    refine Matrix.ext fun p q => ?_
    simp only [A, Matrix.sub_apply, Matrix.add_apply, map_add, Matrix.single_add]
    ring
  calc
    leviRootMat n σ i j x * leviRootMat n σ i j y = (1 + A x) * (1 + A y) := by
      simp [leviRootMat, A, add_sub_assoc]
    _ = 1 + (A x + A y) + A x * A y := by noncomm_ring
    _ = leviRootMat n σ i j (x + y) := by
      rw [hA_mul, add_zero, hlin]
      simp [leviRootMat, A, add_sub_assoc]

/-- Short Levi root transvection (`e_i - e_j`) bundled in `quasiSplitUnitarySubgroup n σ hσ`. -/
def leviRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) :
    Multiplicative E →* quasiSplitUnitarySubgroup n σ hσ where
  toFun x :=
    ⟨{ val := leviRootMat n σ i j (Multiplicative.toAdd x)
       inv := leviRootMat n σ i j (-Multiplicative.toAdd x)
       val_inv := by
         rw [leviRootMat_mul σ hij hj, add_neg_cancel]
         simp [leviRootMat]
       inv_val := by
         rw [leviRootMat_mul σ hij hj, neg_add_cancel]
         simp [leviRootMat] }, by
      rw [mem_quasiSplitUnitarySubgroup]
      have hconj :
          antidiagForm n E * conjTrans σ (leviRootMat n σ i j (Multiplicative.toAdd x)) *
            antidiagForm n E = leviRootMat n σ i j (-Multiplicative.toAdd x) := by
        unfold leviRootMat
        rw [conjTrans_sub, conjTrans_add, conjTrans_one, conjTrans_single, conjTrans_single, hσ,
          mul_sub, mul_add, sub_mul, add_mul, mul_one, antidiagForm_mul_self,
          antidiagForm_mul_single_mul_antidiagForm, antidiagForm_mul_single_mul_antidiagForm,
          Fin.rev_rev, Fin.rev_rev, map_neg]
        refine Matrix.ext fun p q => ?_
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
        split_ifs
        · ring
        · ring
        · ring
        · ring
      calc
        conjTrans σ (leviRootMat n σ i j (Multiplicative.toAdd x)) * antidiagForm n E *
            leviRootMat n σ i j (Multiplicative.toAdd x) =
          antidiagForm n E *
            ((antidiagForm n E * conjTrans σ (leviRootMat n σ i j (Multiplicative.toAdd x)) *
              antidiagForm n E) * leviRootMat n σ i j (Multiplicative.toAdd x)) := by
          simp [← mul_assoc, antidiagForm_mul_self]
        _ = antidiagForm n E := by
          rw [hconj, leviRootMat_mul σ hij hj, neg_add_cancel]
          simp [leviRootMat]⟩
  map_one' := Subtype.ext (Units.ext (by simp [leviRootMat]))
  map_mul' x y := Subtype.ext (Units.ext (by
    change leviRootMat n σ i j (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      leviRootMat n σ i j (Multiplicative.toAdd x) * leviRootMat n σ i j (Multiplicative.toAdd y)
    exact (leviRootMat_mul σ hij hj _ _).symm))

/-- Underlying matrix of `leviRootHom`. -/
@[simp] theorem val_leviRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) (x : Multiplicative E) :
    (leviRootHom σ hσ i j hij hj x).val.val = leviRootMat n σ i j (Multiplicative.toAdd x) := rfl

/-- `leviRootHom` is injective. -/
theorem leviRootHom_injective {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) :
    Function.Injective (leviRootHom σ hσ i j hij hj) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  have hent := congrArg (fun M => M i j) (congrArg Units.val (congrArg Subtype.val hxy))
  have hij_ne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij)
  have hrev_ne : Fin.rev j ≠ i := rev_ne_of_lt_half hj (Nat.lt_trans hij hj)
  simpa [val_leviRootHom, leviRootMat, hij_ne, hrev_ne] using hent

/-- Short Siegel root matrix `I + x E_{i, rev(j)} - σ(x) E_{j, rev(i)}` for `i < j < n / 2`. -/
def siegelRootMat (n : ℕ) (σ : E ≃+* E) (i j : Fin n) (x : E) : Matrix (Fin n) (Fin n) E :=
  1 + Matrix.single i (Fin.rev j) x - Matrix.single j (Fin.rev i) (σ x)

/-- Additivity-to-multiplication law for `siegelRootMat` when `i < j < n / 2`. -/
theorem siegelRootMat_mul {n : ℕ} (σ : E ≃+* E) {i j : Fin n}
    (hij : i.val < j.val) (hj : j.val < n / 2) (x y : E) :
    siegelRootMat n σ i j x * siegelRootMat n σ i j y = siegelRootMat n σ i j (x + y) := by
  let A := fun z : E => Matrix.single i (Fin.rev j) z - Matrix.single j (Fin.rev i) (σ z)
  have hi : i.val < n / 2 := Nat.lt_trans hij hj
  have hA_mul : A x * A y = 0 := by
    dsimp only [A]
    rw [sub_mul, mul_sub, mul_sub,
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hj hi),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hj hj),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi hi),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi hj)]
    simp
  have hlin : A x + A y = A (x + y) := by
    refine Matrix.ext fun p q => ?_
    simp only [A, Matrix.sub_apply, Matrix.add_apply, map_add, Matrix.single_add]
    ring
  calc
    siegelRootMat n σ i j x * siegelRootMat n σ i j y = (1 + A x) * (1 + A y) := by
      simp [siegelRootMat, A, add_sub_assoc]
    _ = 1 + (A x + A y) + A x * A y := by noncomm_ring
    _ = siegelRootMat n σ i j (x + y) := by
      rw [hA_mul, add_zero, hlin]
      simp [siegelRootMat, A, add_sub_assoc]

/-- Short Siegel root transvection (`e_i + e_j`) bundled in `quasiSplitUnitarySubgroup n σ hσ`. -/
def siegelRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) :
    Multiplicative E →* quasiSplitUnitarySubgroup n σ hσ where
  toFun x :=
    ⟨{ val := siegelRootMat n σ i j (Multiplicative.toAdd x)
       inv := siegelRootMat n σ i j (-Multiplicative.toAdd x)
       val_inv := by
         rw [siegelRootMat_mul σ hij hj, add_neg_cancel]
         simp [siegelRootMat]
       inv_val := by
         rw [siegelRootMat_mul σ hij hj, neg_add_cancel]
         simp [siegelRootMat] }, by
      rw [mem_quasiSplitUnitarySubgroup]
      have hconj :
          antidiagForm n E * conjTrans σ (siegelRootMat n σ i j (Multiplicative.toAdd x)) *
            antidiagForm n E = siegelRootMat n σ i j (-Multiplicative.toAdd x) := by
        unfold siegelRootMat
        rw [conjTrans_sub, conjTrans_add, conjTrans_one, conjTrans_single, conjTrans_single, hσ,
          mul_sub, mul_add, sub_mul, add_mul, mul_one, antidiagForm_mul_self,
          antidiagForm_mul_single_mul_antidiagForm, antidiagForm_mul_single_mul_antidiagForm,
          Fin.rev_rev, Fin.rev_rev, map_neg]
        refine Matrix.ext fun p q => ?_
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
        split_ifs
        · ring
        · ring
        · ring
        · ring
      calc
        conjTrans σ (siegelRootMat n σ i j (Multiplicative.toAdd x)) * antidiagForm n E *
            siegelRootMat n σ i j (Multiplicative.toAdd x) =
          antidiagForm n E *
            ((antidiagForm n E * conjTrans σ (siegelRootMat n σ i j (Multiplicative.toAdd x)) *
              antidiagForm n E) * siegelRootMat n σ i j (Multiplicative.toAdd x)) := by
          simp [← mul_assoc, antidiagForm_mul_self]
        _ = antidiagForm n E := by
          rw [hconj, siegelRootMat_mul σ hij hj, neg_add_cancel]
          simp [siegelRootMat]⟩
  map_one' := Subtype.ext (Units.ext (by simp [siegelRootMat]))
  map_mul' x y := Subtype.ext (Units.ext (by
    change siegelRootMat n σ i j (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      siegelRootMat n σ i j (Multiplicative.toAdd x) *
        siegelRootMat n σ i j (Multiplicative.toAdd y)
    exact (siegelRootMat_mul σ hij hj _ _).symm))

/-- Underlying matrix of `siegelRootHom`. -/
@[simp] theorem val_siegelRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) (x : Multiplicative E) :
    (siegelRootHom σ hσ i j hij hj x).val.val = siegelRootMat n σ i j (Multiplicative.toAdd x) :=
  rfl

/-- `siegelRootHom` is injective. -/
theorem siegelRootHom_injective {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i j : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2) :
    Function.Injective (siegelRootHom σ hσ i j hij hj) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  have hent := congrArg (fun M => M i (Fin.rev j)) (congrArg Units.val (congrArg Subtype.val hxy))
  have hi : i.val < n / 2 := Nat.lt_trans hij hj
  have h1 : i ≠ Fin.rev j := (rev_ne_of_lt_half hj hi).symm
  have h2 : j ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hij)
  simpa [val_siegelRootHom, siegelRootMat, h1, h2] using hent

/-- Long antidiagonal root matrix `I + x E_{i, rev(i)}` for `i < n / 2`. -/
def longRootMat (n : ℕ) (i : Fin n) (x : E) : Matrix (Fin n) (Fin n) E :=
  1 + Matrix.single i (Fin.rev i) x

/-- Additivity-to-multiplication law for `longRootMat` when `i < n / 2`. -/
theorem longRootMat_mul {n : ℕ} {i : Fin n} (hi : i.val < n / 2) (x y : E) :
    longRootMat n i x * longRootMat n i y = longRootMat n i (x + y) := by
  have hsq : Matrix.single i (Fin.rev i) x * Matrix.single i (Fin.rev i) y = 0 := by
    rw [Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi hi)]
  calc
    longRootMat n i x * longRootMat n i y =
        (1 + Matrix.single i (Fin.rev i) x) * (1 + Matrix.single i (Fin.rev i) y) := rfl
    _ = 1 + (Matrix.single i (Fin.rev i) x + Matrix.single i (Fin.rev i) y) +
        Matrix.single i (Fin.rev i) x * Matrix.single i (Fin.rev i) y := by noncomm_ring
    _ = longRootMat n i (x + y) := by
      rw [hsq, add_zero, ← Matrix.single_add]
      rfl

/-- `longRootMat n i x` lifted to `GL_n(E)` for `i < n / 2`. -/
def longRootGL {n : ℕ} (i : Fin n) (hi : i.val < n / 2) (x : E) :
    Matrix.GeneralLinearGroup (Fin n) E where
  val := longRootMat n i x
  inv := longRootMat n i (-x)
  val_inv := by
    rw [longRootMat_mul hi, add_neg_cancel]
    simp [longRootMat]
  inv_val := by
    rw [longRootMat_mul hi, neg_add_cancel]
    simp [longRootMat]

/-- Exact trace-zero criterion: `longRootGL i hi x ∈ U_J(n, E, σ) ↔ x + σ x = 0`. -/
theorem longRootGL_mem_quasiSplitUnitarySubgroup_iff {n : ℕ} (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) (i : Fin n) (hi : i.val < n / 2) (x : E) :
    longRootGL i hi x ∈ quasiSplitUnitarySubgroup n σ hσ ↔ x + σ x = 0 := by
  rw [mem_quasiSplitUnitarySubgroup]
  have hrev_ne : i ≠ Fin.rev i := (rev_ne_of_lt_half hi hi).symm
  have hlhs :
      antidiagForm n E *
        (conjTrans σ (longRootGL i hi x).val * antidiagForm n E * (longRootGL i hi x).val) =
      1 + Matrix.single i (Fin.rev i) (x + σ x) := by
    change antidiagForm n E *
        (conjTrans σ (longRootMat n i x) * antidiagForm n E * longRootMat n i x) = _
    have hconj :
        antidiagForm n E * conjTrans σ (longRootMat n i x) * antidiagForm n E =
          longRootMat n i (σ x) := by
      unfold longRootMat
      rw [conjTrans_add, conjTrans_one, conjTrans_single]
      simp [add_mul, mul_add, antidiagForm_mul_self, antidiagForm_mul_single_mul_antidiagForm,
        Fin.rev_rev]
    calc
      antidiagForm n E *
          (conjTrans σ (longRootMat n i x) * antidiagForm n E * longRootMat n i x) =
        (antidiagForm n E * conjTrans σ (longRootMat n i x) * antidiagForm n E) *
          longRootMat n i x := by simp [mul_assoc]
      _ = longRootMat n i (σ x) * longRootMat n i x := by rw [hconj]
      _ = 1 + Matrix.single i (Fin.rev i) (x + σ x) := by
        rw [longRootMat_mul hi, add_comm]
        rfl
  constructor
  · intro h
    rw [h, antidiagForm_mul_self] at hlhs
    have hent := congrArg (fun M => M i (Fin.rev i)) hlhs
    simpa [hrev_ne] using hent.symm
  · intro hx
    calc
      conjTrans σ (longRootGL i hi x).val * antidiagForm n E * (longRootGL i hi x).val =
        antidiagForm n E *
          (antidiagForm n E *
            (conjTrans σ (longRootGL i hi x).val * antidiagForm n E * (longRootGL i hi x).val)) :=
        by simp [← mul_assoc, antidiagForm_mul_self]
      _ = antidiagForm n E := by
        rw [hlhs, hx, Matrix.single_zero, add_zero, mul_one]

/-- Long antidiagonal root embedding `Multiplicative (traceZeroAddSubgroup σ) →* U_J(n, E, σ)`. -/
def longRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin n) (hi : i.val < n / 2) :
    Multiplicative (traceZeroAddSubgroup σ) →* quasiSplitUnitarySubgroup n σ hσ where
  toFun x :=
    ⟨longRootGL i hi (Multiplicative.toAdd x).val,
      (longRootGL_mem_quasiSplitUnitarySubgroup_iff σ hσ i hi _).mpr
        (Multiplicative.toAdd x).prop⟩
  map_one' := Subtype.ext (Units.ext (by simp [longRootGL, longRootMat]))
  map_mul' x y := Subtype.ext (Units.ext (by
    change longRootMat n i ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
      longRootMat n i (Multiplicative.toAdd x).val * longRootMat n i (Multiplicative.toAdd y).val
    exact (longRootMat_mul hi _ _).symm))

/-- Underlying matrix of `longRootHom`. -/
@[simp] theorem val_longRootHom {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin n) (hi : i.val < n / 2) (x : Multiplicative (traceZeroAddSubgroup σ)) :
    (longRootHom σ hσ i hi x).val.val = longRootMat n i (Multiplicative.toAdd x).val := rfl

/-- `longRootHom` is injective. -/
theorem longRootHom_injective {n : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin n) (hi : i.val < n / 2) :
    Function.Injective (longRootHom σ hσ i hi) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  have hent := congrArg (fun M => M i (Fin.rev i)) (congrArg Units.val (congrArg Subtype.val hxy))
  have hne : i ≠ Fin.rev i := (rev_ne_of_lt_half hi hi).symm
  simpa [val_longRootHom, longRootMat, hne] using hent

/-- Conjugation of `leviRootHom` (`e_i - e_j`) by `evenTorusHom` scales `x` by `a_i * a_j⁻¹`. -/
theorem evenTorus_conj_leviRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → Eˣ) (i j : Fin (2 * r)) (hij : i.val < j.val) (hj : j.val < (2 * r) / 2)
    (x : Multiplicative E) :
    let hi_r : i.val < r := by omega
    let hj_r : j.val < r := by omega
    evenTorusHom r σ hσ a * leviRootHom σ hσ i j hij hj x * (evenTorusHom r σ hσ a)⁻¹ =
      leviRootHom σ hσ i j hij hj
        (Multiplicative.ofAdd
          ((a ⟨i.val, hi_r⟩ : E) * (((a ⟨j.val, hj_r⟩)⁻¹ : Eˣ) : E) *
            Multiplicative.toAdd x)) := by
  intro hi_r hj_r
  apply Subtype.ext
  apply Units.ext
  change (diagonalGL (evenTorusDiagUnits r σ a)).val *
      leviRootMat (2 * r) σ i j (Multiplicative.toAdd x) *
      ((diagonalGL (evenTorusDiagUnits r σ a))⁻¹).val =
    leviRootMat (2 * r) σ i j
      ((a ⟨i.val, hi_r⟩ : E) * (((a ⟨j.val, hj_r⟩)⁻¹ : Eˣ) : E) * Multiplicative.toAdd x)
  unfold leviRootMat
  simp only [sub_mul, add_mul, mul_sub, mul_add, mul_one, Units.mul_inv]
  rw [diagonalGL_conj_single, diagonalGL_conj_single,
    evenTorusDiagUnits_lt σ a i hi_r, evenTorusDiagUnits_lt σ a j hj_r,
    evenTorusDiagUnits_rev_of_lt σ a i hi_r, evenTorusDiagUnits_rev_of_lt σ a j hj_r, inv_inv]
  simp only [coe_unitConj, coe_inv_unitConj]
  have hsc :
      σ (((a ⟨j.val, hj_r⟩)⁻¹ : Eˣ) : E) * σ (a ⟨i.val, hi_r⟩ : E) *
          σ (Multiplicative.toAdd x) =
        σ ((a ⟨i.val, hi_r⟩ : E) * (((a ⟨j.val, hj_r⟩)⁻¹ : Eˣ) : E) * Multiplicative.toAdd x) :=
    by
    rw [map_mul, map_mul]
    ring
  rw [hsc]

/-- Conjugation of `siegelRootHom` (`e_i + e_j`) by `evenTorusHom` scales `x` by `a_i * σ(a_j)`. -/
theorem evenTorus_conj_siegelRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → Eˣ) (i j : Fin (2 * r)) (hij : i.val < j.val) (hj : j.val < (2 * r) / 2)
    (x : Multiplicative E) :
    let hi_r : i.val < r := by omega
    let hj_r : j.val < r := by omega
    evenTorusHom r σ hσ a * siegelRootHom σ hσ i j hij hj x * (evenTorusHom r σ hσ a)⁻¹ =
      siegelRootHom σ hσ i j hij hj
        (Multiplicative.ofAdd
          ((a ⟨i.val, hi_r⟩ : E) * σ (a ⟨j.val, hj_r⟩ : E) * Multiplicative.toAdd x)) := by
  intro hi_r hj_r
  apply Subtype.ext
  apply Units.ext
  change (diagonalGL (evenTorusDiagUnits r σ a)).val *
      siegelRootMat (2 * r) σ i j (Multiplicative.toAdd x) *
      ((diagonalGL (evenTorusDiagUnits r σ a))⁻¹).val =
    siegelRootMat (2 * r) σ i j
      ((a ⟨i.val, hi_r⟩ : E) * σ (a ⟨j.val, hj_r⟩ : E) * Multiplicative.toAdd x)
  unfold siegelRootMat
  simp only [sub_mul, add_mul, mul_sub, mul_add, mul_one, Units.mul_inv]
  rw [diagonalGL_conj_single, diagonalGL_conj_single,
    evenTorusDiagUnits_lt σ a i hi_r, evenTorusDiagUnits_lt σ a j hj_r,
    evenTorusDiagUnits_rev_of_lt σ a i hi_r, evenTorusDiagUnits_rev_of_lt σ a j hj_r,
    inv_inv, inv_inv]
  simp only [coe_unitConj]
  have hsc :
      (a ⟨j.val, hj_r⟩ : E) * σ (a ⟨i.val, hi_r⟩ : E) * σ (Multiplicative.toAdd x) =
        σ ((a ⟨i.val, hi_r⟩ : E) * σ (a ⟨j.val, hj_r⟩ : E) * Multiplicative.toAdd x) := by
    rw [map_mul, map_mul, hσ]
    ring
  rw [hsc]

/-- On `evenSplitTorusHom`, conjugation scales `siegelRootHom` (`e_i + e_j`) by `a_i * a_j`. -/
theorem evenSplitTorus_conj_siegelRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → (fixedSubring σ)ˣ) (i j : Fin (2 * r))
    (hij : i.val < j.val) (hj : j.val < (2 * r) / 2) (x : Multiplicative E) :
    let hi_r : i.val < r := by omega
    let hj_r : j.val < r := by omega
    evenSplitTorusHom r σ hσ a * siegelRootHom σ hσ i j hij hj x *
        (evenSplitTorusHom r σ hσ a)⁻¹ =
      siegelRootHom σ hσ i j hij hj
        (Multiplicative.ofAdd
          ((a ⟨i.val, hi_r⟩ : E) * (a ⟨j.val, hj_r⟩ : E) * Multiplicative.toAdd x)) := by
  intro hi_r hj_r
  have hfix : σ (a ⟨j.val, hj_r⟩ : E) = (a ⟨j.val, hj_r⟩ : E) := (a ⟨j.val, hj_r⟩).val.prop
  rw [evenSplitTorusHom_apply, evenTorus_conj_siegelRootHom]
  congr 2
  change (a ⟨i.val, hi_r⟩ : E) * σ (a ⟨j.val, hj_r⟩ : E) * Multiplicative.toAdd x = _
  rw [hfix]

/-- Conjugation of `longRootHom` (`2 e_i`) by `evenTorusHom` scales `x` by `a_i * σ(a_i)`. -/
theorem evenTorus_conj_longRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → Eˣ) (i : Fin (2 * r)) (hi : i.val < (2 * r) / 2)
    (x : Multiplicative (traceZeroAddSubgroup σ)) :
    let hi_r : i.val < r := by omega
    evenTorusHom r σ hσ a * longRootHom σ hσ i hi x * (evenTorusHom r σ hσ a)⁻¹ =
      longRootHom σ hσ i hi
        (Multiplicative.ofAdd
          ⟨(a ⟨i.val, hi_r⟩ : E) * σ (a ⟨i.val, hi_r⟩ : E) * (Multiplicative.toAdd x).val,
            mul_sigma_smul_mem_traceZeroAddSubgroup σ hσ (a ⟨i.val, hi_r⟩ : E)
              (Multiplicative.toAdd x).prop⟩) := by
  intro hi_r
  apply Subtype.ext
  apply Units.ext
  change (diagonalGL (evenTorusDiagUnits r σ a)).val *
      longRootMat (2 * r) i (Multiplicative.toAdd x).val *
      ((diagonalGL (evenTorusDiagUnits r σ a))⁻¹).val = _
  unfold longRootMat
  simp only [add_mul, mul_add, mul_one, Units.mul_inv]
  rw [diagonalGL_conj_single, evenTorusDiagUnits_lt σ a i hi_r,
    evenTorusDiagUnits_rev_of_lt σ a i hi_r, inv_inv, coe_unitConj]
  rfl

/-- On `evenSplitTorusHom` (`A(F)`), conjugation scales `longRootHom` by `(a_i)^2`. -/
theorem evenSplitTorus_conj_longRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin r → (fixedSubring σ)ˣ) (i : Fin (2 * r)) (hi : i.val < (2 * r) / 2)
    (x : Multiplicative (traceZeroAddSubgroup σ)) :
    let hi_r : i.val < r := by omega
    evenSplitTorusHom r σ hσ a * longRootHom σ hσ i hi x * (evenSplitTorusHom r σ hσ a)⁻¹ =
      longRootHom σ hσ i hi
        (Multiplicative.ofAdd
          ⟨((a ⟨i.val, hi_r⟩).val : E) ^ 2 * (Multiplicative.toAdd x).val, by
            have hfix : σ ((a ⟨i.val, hi_r⟩).val : E) = ((a ⟨i.val, hi_r⟩).val : E) :=
              (a ⟨i.val, hi_r⟩).val.prop
            have hmem := mul_sigma_smul_mem_traceZeroAddSubgroup σ hσ
              ((a ⟨i.val, hi_r⟩).val : E) (Multiplicative.toAdd x).prop
            rwa [hfix, ← sq] at hmem⟩) := by
  intro hi_r
  have hfix : σ ((a ⟨i.val, hi_r⟩).val : E) = ((a ⟨i.val, hi_r⟩).val : E) :=
    (a ⟨i.val, hi_r⟩).val.prop
  rw [evenSplitTorusHom_apply, evenTorus_conj_longRootHom]
  congr 1
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change ((a ⟨i.val, hi_r⟩).val : E) * σ ((a ⟨i.val, hi_r⟩).val : E) *
      (Multiplicative.toAdd x).val =
    ((a ⟨i.val, hi_r⟩).val : E) ^ 2 * (Multiplicative.toAdd x).val
  rw [hfix, sq]

/-- Conjugation of `longRootHom` by `oddTorusHom` scales `x` by `a_i * σ(a_i)`. -/
theorem oddTorus_conj_longRootHom {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (p : (Fin r → Eˣ) × normOneUnits σ) (i : Fin (2 * r + 1)) (hi : i.val < (2 * r + 1) / 2)
    (x : Multiplicative (traceZeroAddSubgroup σ)) :
    let hi_r : i.val < r := by omega
    oddTorusHom r σ hσ p * longRootHom σ hσ i hi x * (oddTorusHom r σ hσ p)⁻¹ =
      longRootHom σ hσ i hi
        (Multiplicative.ofAdd
          ⟨(p.1 ⟨i.val, hi_r⟩ : E) * σ (p.1 ⟨i.val, hi_r⟩ : E) * (Multiplicative.toAdd x).val,
            mul_sigma_smul_mem_traceZeroAddSubgroup σ hσ (p.1 ⟨i.val, hi_r⟩ : E)
              (Multiplicative.toAdd x).prop⟩) := by
  intro hi_r
  apply Subtype.ext
  apply Units.ext
  change (diagonalGL (oddTorusDiagUnits r σ p)).val *
      longRootMat (2 * r + 1) i (Multiplicative.toAdd x).val *
      ((diagonalGL (oddTorusDiagUnits r σ p))⁻¹).val = _
  unfold longRootMat
  simp only [add_mul, mul_add, mul_one, Units.mul_inv]
  rw [diagonalGL_conj_single, oddTorusDiagUnits_lt σ p i hi_r,
    oddTorusDiagUnits_rev_of_lt σ p i hi_r, inv_inv, coe_unitConj]
  rfl

/-- Odd-rank Heisenberg unipotent matrix `I + x E_{i, r} - σ(x) E_{r, rev(i)} + z E_{i, rev(i)}`. -/
def oddHeisenbergMat (r : ℕ) (σ : E ≃+* E) (i : Fin r) (x z : E) :
    Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) E :=
  let i' : Fin (2 * r + 1) := ⟨i.val, by omega⟩
  let m : Fin (2 * r + 1) := ⟨r, by omega⟩
  1 + Matrix.single i' m x - Matrix.single m (Fin.rev i') (σ x) + Matrix.single i' (Fin.rev i') z

/-- Product formula for `oddHeisenbergMat`. -/
theorem oddHeisenbergMat_mul (r : ℕ) (σ : E ≃+* E) (i : Fin r) (x₁ z₁ x₂ z₂ : E) :
    oddHeisenbergMat r σ i x₁ z₁ * oddHeisenbergMat r σ i x₂ z₂ =
      oddHeisenbergMat r σ i (x₁ + x₂) (z₁ + z₂ - x₁ * σ x₂) := by
  unfold oddHeisenbergMat
  dsimp only
  let i' : Fin (2 * r + 1) := ⟨i.val, by omega⟩
  let m : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hi_lt := i.isLt
  have hm_ne_i : m ≠ i' := by
    intro h
    have hv := congrArg Fin.val h
    change r = i.val at hv
    omega
  have hi_half : i'.val < (2 * r + 1) / 2 := by
    change i.val < (2 * r + 1) / 2
    omega
  have hrev_ne_m : Fin.rev i' ≠ m := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_rev] at hv
    change 2 * r + 1 - (i.val + 1) = r at hv
    omega
  let N₁ := Matrix.single i' m x₁ - Matrix.single m (Fin.rev i') (σ x₁) +
    Matrix.single i' (Fin.rev i') z₁
  let N₂ := Matrix.single i' m x₂ - Matrix.single m (Fin.rev i') (σ x₂) +
    Matrix.single i' (Fin.rev i') z₂
  have hN_mul : N₁ * N₂ = Matrix.single i' (Fin.rev i') (-(x₁ * σ x₂)) := by
    dsimp only [N₁, N₂]
    rw [mul_add, mul_sub, add_mul, add_mul, add_mul, sub_mul, sub_mul, sub_mul,
      Matrix.single_mul_single_of_ne (h := hm_ne_i),
      Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (h := hm_ne_i),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi_half hi_half),
      Matrix.single_mul_single_of_ne (h := hrev_ne_m),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi_half hi_half),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi_half hi_half),
      Matrix.single_mul_single_of_ne (h := hrev_ne_m),
      Matrix.single_mul_single_of_ne (h := rev_ne_of_lt_half hi_half hi_half)]
    simp only [sub_zero, add_zero, zero_sub, Matrix.single_neg]
  calc
    (1 + Matrix.single i' m x₁ - Matrix.single m (Fin.rev i') (σ x₁) +
        Matrix.single i' (Fin.rev i') z₁) *
      (1 + Matrix.single i' m x₂ - Matrix.single m (Fin.rev i') (σ x₂) +
        Matrix.single i' (Fin.rev i') z₂) = (1 + N₁) * (1 + N₂) := by
      simp [N₁, N₂, add_sub_assoc, add_assoc]
    _ = 1 + N₁ + N₂ + N₁ * N₂ := by noncomm_ring
    _ = 1 + Matrix.single i' m (x₁ + x₂) - Matrix.single m (Fin.rev i') (σ (x₁ + x₂)) +
        Matrix.single i' (Fin.rev i') (z₁ + z₂ - x₁ * σ x₂) := by
      rw [hN_mul]
      refine Matrix.ext fun p q => ?_
      simp only [N₁, N₂, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, map_add]
      split_ifs
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring

/-- Odd-rank Heisenberg unipotent element in `quasiSplitUnitarySubgroup (2*r+1) σ hσ`
attached to `(x, z)` satisfying `z + σ z + x * σ x = 0`. -/
def oddHeisenbergUnitary (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin r) (x z : E) (hxz : z + σ z + x * σ x = 0) :
    quasiSplitUnitarySubgroup (2 * r + 1) σ hσ :=
  ⟨{ val := oddHeisenbergMat r σ i x z
     inv := oddHeisenbergMat r σ i (-x) (σ z)
     val_inv := by
       rw [oddHeisenbergMat_mul, map_neg, mul_neg, sub_neg_eq_add, add_neg_cancel, hxz]
       simp [oddHeisenbergMat]
     inv_val := by
       rw [oddHeisenbergMat_mul]
       have hz : σ z + z - (-x) * σ x = 0 := by
         calc
           σ z + z - (-x) * σ x = z + σ z + x * σ x := by ring
           _ = 0 := hxz
       rw [neg_add_cancel, hz]
       simp [oddHeisenbergMat] }, by
    rw [mem_quasiSplitUnitarySubgroup]
    have hconj :
        antidiagForm (2 * r + 1) E * conjTrans σ (oddHeisenbergMat r σ i x z) *
          antidiagForm (2 * r + 1) E = oddHeisenbergMat r σ i (-x) (σ z) := by
      unfold oddHeisenbergMat
      dsimp only
      have hrev_m : Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
        ext
        rw [Fin.val_rev]
        change 2 * r + 1 - (r + 1) = r
        omega
      rw [conjTrans_add, conjTrans_sub, conjTrans_add, conjTrans_one, conjTrans_single,
        conjTrans_single, conjTrans_single, hσ,
        mul_add, mul_sub, mul_add, add_mul, sub_mul, add_mul, mul_one,
        antidiagForm_mul_self, antidiagForm_mul_single_mul_antidiagForm,
        antidiagForm_mul_single_mul_antidiagForm, antidiagForm_mul_single_mul_antidiagForm,
        Fin.rev_rev, hrev_m, map_neg]
      refine Matrix.ext fun p q => ?_
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
      split_ifs
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
    have hz : σ z + z - (-x) * σ x = 0 := by
      calc
        σ z + z - (-x) * σ x = z + σ z + x * σ x := by ring
        _ = 0 := hxz
    calc
      conjTrans σ (oddHeisenbergMat r σ i x z) * antidiagForm (2 * r + 1) E *
          oddHeisenbergMat r σ i x z =
        antidiagForm (2 * r + 1) E *
          ((antidiagForm (2 * r + 1) E * conjTrans σ (oddHeisenbergMat r σ i x z) *
            antidiagForm (2 * r + 1) E) * oddHeisenbergMat r σ i x z) := by
        simp [← mul_assoc, antidiagForm_mul_self]
      _ = antidiagForm (2 * r + 1) E := by
        rw [hconj, oddHeisenbergMat_mul, neg_add_cancel, hz]
        simp [oddHeisenbergMat]⟩

end RootSubgroups

/-! ### Part III: Sharpness Theorems, Cocharacter Parity, and Rank-`1..4` Witnesses -/

section SharpnessAndWitnesses

variable {E : Type*} [CommRing E]

private lemma upperUnitriangular2_eq_longRootMat (x : E) :
    Matrix.of ![![1, x], ![0, 1]] = longRootMat 2 (0 : Fin 2) x := by
  refine Matrix.ext fun i j => ?_
  fin_cases i
  · fin_cases j
    · simp [longRootMat]
    · simp [longRootMat, Fin.rev]
  · fin_cases j
    · simp [longRootMat]
    · simp [longRootMat]

/-- Concrete `2 × 2` upper unitriangular matrix `Matrix.of ![![1, x], ![0, 1]]` in `GL_2(E)`. -/
def upperUnitriangular2GL (x : E) : Matrix.GeneralLinearGroup (Fin 2) E where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by
    rw [upperUnitriangular2_eq_longRootMat, upperUnitriangular2_eq_longRootMat,
      longRootMat_mul (by decide : (0 : Fin 2).val < 2 / 2), add_neg_cancel]
    simp [longRootMat]
  inv_val := by
    rw [upperUnitriangular2_eq_longRootMat, upperUnitriangular2_eq_longRootMat,
      longRootMat_mul (by decide : (0 : Fin 2).val < 2 / 2), neg_add_cancel]
    simp [longRootMat]

/-- Underlying matrix of `upperUnitriangular2GL x` is `Matrix.of ![![1, x], ![0, 1]]`. -/
@[simp] theorem val_upperUnitriangular2GL (x : E) :
    (upperUnitriangular2GL x).val = Matrix.of ![![1, x], ![0, 1]] := rfl

/-- Sharpness equivalence: the `2 × 2` upper unitriangular matrix `![![1, x], ![0, 1]]` lies in
`quasiSplitUnitarySubgroup 2 σ hσ` if and only if `x + σ x = 0`. -/
theorem upperUnitriangular2GL_mem_quasiSplitUnitary_iff (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) (x : E) :
    upperUnitriangular2GL x ∈ quasiSplitUnitarySubgroup 2 σ hσ ↔ x + σ x = 0 := by
  have heq : upperUnitriangular2GL x = longRootGL (0 : Fin 2) (by decide) x :=
    Units.ext (upperUnitriangular2_eq_longRootMat x)
  rw [heq]
  exact longRootGL_mem_quasiSplitUnitarySubgroup_iff σ hσ (0 : Fin 2) (by decide) x

/-- Cocharacter evaluation `m ↦ evenTorusHom r σ hσ (fun k => ϖ ^ (m k))` along a unit `ϖ : Eˣ`. -/
def evenCocharEval (r : ℕ) (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (ϖ : Eˣ) (m : Fin r → ℤ) : quasiSplitUnitarySubgroup (2 * r) σ hσ :=
  evenTorusHom r σ hσ (fun k => ϖ ^ (m k))

/-- Inert uniformizer theorem (`σ ϖ = ϖ`): every integer cocharacter tuple `m : Fin r → ℤ`
produces untwisted powers `ϖ ^ (m k)` at `k` and `ϖ ^ (-m k)` at `rev k`, with `ϖ ^ (m k)` in
`fixedUnits σ` for all `m k : ℤ`. -/
theorem evenCocharEval_inert {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    {ϖ : Eˣ} (hϖ : σ (ϖ : E) = (ϖ : E)) (m : Fin r → ℤ) (k : Fin r) :
    let idx : Fin (2 * r) := ⟨k.val, by omega⟩
    (evenCocharEval r σ hσ ϖ m).val.val idx idx = ((ϖ ^ (m k) : Eˣ) : E) ∧
      (evenCocharEval r σ hσ ϖ m).val.val (Fin.rev idx) (Fin.rev idx) =
        ((ϖ ^ (-m k) : Eˣ) : E) ∧
      ϖ ^ (m k) ∈ fixedUnits σ := by
  intro idx
  have hk : idx.val < r := k.isLt
  have hidx : (⟨idx.val, hk⟩ : Fin r) = k := rfl
  have hu : unitConj σ ϖ = ϖ := Units.ext hϖ
  have hpow : unitConj σ (ϖ ^ (m k)) = ϖ ^ (m k) := by rw [map_zpow, hu]
  refine ⟨?_, ?_, congrArg Units.val hpow⟩
  · simp only [evenCocharEval, val_evenTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
      evenTorusDiagUnits_lt σ _ idx hk, hidx]
  · simp only [evenCocharEval, val_evenTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
      evenTorusDiagUnits_rev_of_lt σ _ idx hk, hidx, hpow, zpow_neg]

/-- Ramified skew uniformizer theorem (`σ ϖ_E = -ϖ_E`): at `rev k`, the cocharacter evaluation
introduces the exact parity sign `(-1)^(m k) * ϖ_E^(-m k)`. -/
theorem evenCocharEval_ramified_skew {r : ℕ} (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    {ϖ : Eˣ} (hϖ : σ (ϖ : E) = -(ϖ : E)) (m : Fin r → ℤ) (k : Fin r) :
    let idx : Fin (2 * r) := ⟨k.val, by omega⟩
    (evenCocharEval r σ hσ ϖ m).val.val idx idx = ((ϖ ^ (m k) : Eˣ) : E) ∧
      (evenCocharEval r σ hσ ϖ m).val.val (Fin.rev idx) (Fin.rev idx) =
        (((-1 : Eˣ) ^ (m k) : Eˣ) : E) * ((ϖ ^ (-m k) : Eˣ) : E) := by
  intro idx
  have hk : idx.val < r := k.isLt
  have hidx : (⟨idx.val, hk⟩ : Fin r) = k := rfl
  have hu : unitConj σ ϖ = (-1 : Eˣ) * ϖ := by
    ext
    simp [hϖ]
  have hsq : (-1 : Eˣ) * (-1 : Eˣ) = 1 := by
    ext
    simp
  have hneg_inv : ((-1 : Eˣ) ^ (m k))⁻¹ = (-1 : Eˣ) ^ (m k) := by
    rw [← inv_zpow, inv_eq_of_mul_eq_one_right hsq]
  have hpow : (unitConj σ (ϖ ^ (m k)))⁻¹ = (-1 : Eˣ) ^ (m k) * ϖ ^ (-m k) := by
    rw [map_zpow, hu, mul_zpow, mul_inv, hneg_inv, zpow_neg]
  refine ⟨?_, ?_⟩
  · simp only [evenCocharEval, val_evenTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
      evenTorusDiagUnits_lt σ _ idx hk, hidx]
  · simp only [evenCocharEval, val_evenTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
      evenTorusDiagUnits_rev_of_lt σ _ idx hk, hidx, hpow, Units.val_mul]

/-- Odd cocharacter exponents fail `σ`-fixedness for a skew uniformizer when `(2 : E) ≠ 0`,
whereas even exponents `2 * d` always lie in `fixedUnits σ`. -/
theorem skew_uniformizer_parity_dichotomy (σ : E ≃+* E) {ϖ : Eˣ}
    (hϖ : σ (ϖ : E) = -(ϖ : E)) (h2 : (2 : E) ≠ 0) (d : ℤ) :
    ϖ ^ (1 : ℤ) ∉ fixedUnits σ ∧ ϖ ^ (2 * d) ∈ fixedUnits σ := by
  refine ⟨?_, ?_⟩
  · rw [mem_fixedUnits, zpow_one, hϖ]
    intro heq
    have hsum : (2 : E) * (ϖ : E) = 0 := by
      calc
        (2 : E) * (ϖ : E) = (ϖ : E) + (ϖ : E) := two_mul (ϖ : E)
        _ = -(ϖ : E) + (ϖ : E) := by nth_rw 1 [← heq]
        _ = 0 := neg_add_cancel (ϖ : E)
    apply h2
    calc
      (2 : E) = ((2 : E) * (ϖ : E)) * ((ϖ⁻¹ : Eˣ) : E) := by
        rw [mul_assoc, ϖ.mul_inv, mul_one]
      _ = 0 := by rw [hsum, zero_mul]
  · rw [mem_fixedUnits]
    have hu : unitConj σ ϖ = (-1 : Eˣ) * ϖ := by
      ext
      simp [hϖ]
    have hsq : (-1 : Eˣ) * (-1 : Eˣ) = 1 := by
      ext
      simp
    have heven : unitConj σ (ϖ ^ (2 * d)) = ϖ ^ (2 * d) := by
      rw [map_zpow, hu, mul_zpow, zpow_mul, zpow_two, hsq, one_zpow, one_mul]
    exact congrArg Units.val heven

end SharpnessAndWitnesses

section ConcreteRankWitnesses

/-- Concrete `n = 1` non-identity unitary witness `[i] ∈ U_J(1, ℤ[i])`. -/
def gaussUnitary1I : quasiSplitUnitarySubgroup 1 gaussConj gaussConj_involutive :=
  oddTorusHom 0 gaussConj gaussConj_involutive (1, ⟨gaussUnitI, gaussUnitI_mem_normOneUnits.1⟩)

/-- `gaussUnitary1I` is distinct from `1` in `U_J(1, ℤ[i])`. -/
theorem gaussUnitary1I_ne_one : gaussUnitary1I ≠ 1 := by
  intro h
  have hent := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩)
    (congrArg Units.val (congrArg Subtype.val h))
  simp only [gaussUnitary1I, val_oddTorusHom, val_diagonalGL, Matrix.diagonal_apply_eq,
    oddTorusDiagUnits_mid] at hent
  have him : (1 : ℤ) = 0 := congrArg Zsqrtd.im hent
  omega

/-- Concrete `n = 2` family of trace-zero long-root unipotents `![![1, k i], ![0, 1]]`. -/
def gaussUnitary2Long (k : ℤ) : quasiSplitUnitarySubgroup 2 gaussConj gaussConj_involutive :=
  longRootHom gaussConj gaussConj_involutive (0 : Fin 2) (by decide)
    (Multiplicative.ofAdd ⟨⟨0, k⟩, by
      rw [mem_traceZeroAddSubgroup, gaussConj_mk]
      ext
      · simp
      · simp⟩)

/-- For `k ≠ 0`, `gaussUnitary2Long k` is genuinely non-diagonal (`entry (0, 1) = ⟨0, k⟩ ≠ 0`). -/
theorem gaussUnitary2Long_offDiag_ne_zero {k : ℤ} (hk : k ≠ 0) :
    (gaussUnitary2Long k).val.val 0 1 ≠ 0 := by
  intro h
  have him : k = 0 := by
    simpa [gaussUnitary2Long, longRootMat] using congrArg Zsqrtd.im h
  exact hk him

/-- Sharpness counterexample over `ℤ[i]`: at `x = 1`, `x + gaussConj x = 2 ≠ 0`, refuting
membership of `upperUnitriangular2GL 1` in `U_J(2, ℤ[i])`. -/
theorem upperUnitriangular2GL_one_not_mem_gaussUnitary :
    (1 : Zsqrtd (-1)) + gaussConj 1 ≠ 0 ∧
      upperUnitriangular2GL (1 : Zsqrtd (-1)) ∉
        quasiSplitUnitarySubgroup 2 gaussConj gaussConj_involutive := by
  have htr : (1 : Zsqrtd (-1)) + gaussConj 1 ≠ 0 := by
    intro h
    have hre := congrArg Zsqrtd.re h
    change (2 : ℤ) = 0 at hre
    omega
  exact ⟨htr, mt (upperUnitriangular2GL_mem_quasiSplitUnitary_iff gaussConj
    gaussConj_involutive 1).mp htr⟩

/-- Concrete `n = 3` non-diagonal Heisenberg unitary witness in `U_J(3, ℤ[i])` (`x = 1 + i`,
`z = -1`). -/
def gaussUnitary3Heisenberg : quasiSplitUnitarySubgroup 3 gaussConj gaussConj_involutive :=
  oddHeisenbergUnitary 1 gaussConj gaussConj_involutive ⟨0, by decide⟩ ⟨1, 1⟩ ⟨-1, 0⟩ (by decide)

/-- `gaussUnitary3Heisenberg` has non-zero superdiagonal entries `(0, 1)` and `(0, 2)`. -/
theorem gaussUnitary3Heisenberg_nonDiag :
    gaussUnitary3Heisenberg.val.val 0 1 = ⟨1, 1⟩ ∧
      gaussUnitary3Heisenberg.val.val 0 2 = ⟨-1, 0⟩ :=
  ⟨by decide, by decide⟩

/-- Concrete `n = 4` non-diagonal Levi short-root unitary witness in `U_J(4, ℤ[i])`. -/
def gaussUnitary4Levi : quasiSplitUnitarySubgroup 4 gaussConj gaussConj_involutive :=
  leviRootHom gaussConj gaussConj_involutive (0 : Fin 4) (1 : Fin 4) (by decide) (by decide)
    (Multiplicative.ofAdd ⟨1, 1⟩)

/-- Concrete `n = 4` non-diagonal Siegel short-root unitary witness in `U_J(4, ℤ[i])`. -/
def gaussUnitary4Siegel : quasiSplitUnitarySubgroup 4 gaussConj gaussConj_involutive :=
  siegelRootHom gaussConj gaussConj_involutive (0 : Fin 4) (1 : Fin 4) (by decide) (by decide)
    (Multiplicative.ofAdd ⟨1, 1⟩)

/-- Both `n = 4` short-root witnesses are non-diagonal and distinct. -/
theorem gaussUnitary4_short_witnesses_nonDiag :
    gaussUnitary4Levi.val.val 0 1 = ⟨1, 1⟩ ∧
      gaussUnitary4Siegel.val.val 0 2 = ⟨1, 1⟩ ∧
      gaussUnitary4Levi ≠ gaussUnitary4Siegel := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hent := congrArg (fun M => M 0 1) (congrArg Units.val (congrArg Subtype.val h))
  have hre : (1 : ℤ) = 0 := by
    simpa [gaussUnitary4Levi, gaussUnitary4Siegel, leviRootMat, siegelRootMat, Fin.rev] using
      congrArg Zsqrtd.re hent
  omega

/-- Inert rational prime unit `ϖ = 3` in `(QuadraticAlgebra ℚ (-1) 0)ˣ` (`σ ϖ = ϖ`). -/
def gaussRatInertThree : (QuadraticAlgebra ℚ (-1) 0)ˣ where
  val := ⟨3, 0⟩
  inv := ⟨1 / 3, 0⟩
  val_inv := by
    ext
    · change (3 : ℚ) * (1 / 3) + (-1) * 0 * 0 = 1
      norm_num
    · change (3 : ℚ) * 0 + 0 * (1 / 3) + 0 * 0 * 0 = 0
      norm_num
  inv_val := by
    ext
    · change (1 / 3 : ℚ) * 3 + (-1) * 0 * 0 = 1
      norm_num
    · change (1 / 3 : ℚ) * 0 + 0 * 3 + 0 * 0 * 0 = 0
      norm_num

/-- Skew Gaussian-rational uniformizer `ϖ_E = 2i` in `(QuadraticAlgebra ℚ (-1) 0)ˣ`
satisfying `σ ϖ_E = -ϖ_E`. -/
def gaussRatSkewTwoI : (QuadraticAlgebra ℚ (-1) 0)ˣ where
  val := ⟨0, 2⟩
  inv := ⟨0, -1 / 2⟩
  val_inv := by
    ext
    · norm_num
    · norm_num
  inv_val := by
    ext
    · norm_num
    · norm_num

/-- Concrete contrast over `ℚ(i)` at cocharacter weight `m = ![1]`: inert `3` yields `1 / 3` at
`rev 0`, whereas skew `2i` introduces a `-1` sign, yielding `-((2i)⁻¹)`. -/
theorem gaussRat_inert_vs_skew_cochar_witness :
    (evenCocharEval 1 gaussRatConj gaussRatConj_involutive gaussRatInertThree ![1]).val.val 1 1 =
        ⟨(1 / 3 : ℚ), (0 : ℚ)⟩ ∧
      (evenCocharEval 1 gaussRatConj gaussRatConj_involutive gaussRatSkewTwoI ![1]).val.val 1 1 =
        ((-1 : QuadraticAlgebra ℚ (-1) 0) *
          ((gaussRatSkewTwoI⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0)) := by
  have hinert : gaussRatConj (gaussRatInertThree : QuadraticAlgebra ℚ (-1) 0) =
      (gaussRatInertThree : QuadraticAlgebra ℚ (-1) 0) := by
    change gaussRatConj ⟨(3 : ℚ), (0 : ℚ)⟩ = ⟨(3 : ℚ), (0 : ℚ)⟩
    rw [gaussRatConj_mk, neg_zero]
  have hskew : gaussRatConj (gaussRatSkewTwoI : QuadraticAlgebra ℚ (-1) 0) =
      -(gaussRatSkewTwoI : QuadraticAlgebra ℚ (-1) 0) := by
    change gaussRatConj ⟨(0 : ℚ), (2 : ℚ)⟩ = -⟨(0 : ℚ), (2 : ℚ)⟩
    rw [gaussRatConj_mk]
    ext
    · change (0 : ℚ) = -(0 : ℚ)
      norm_num
    · rfl
  have h1 := (evenCocharEval_inert gaussRatConj gaussRatConj_involutive hinert ![1] 0).2.1
  have h2 := (evenCocharEval_ramified_skew gaussRatConj gaussRatConj_involutive hskew ![1] 0).2
  refine ⟨?_, ?_⟩
  · simpa [Fin.rev, gaussRatInertThree, zpow_neg_one] using h1
  · simpa [Fin.rev, zpow_one, zpow_neg_one] using h2

end ConcreteRankWitnesses

end UnramifiedUnitarySatake.SplitTorusUnipotent

end
