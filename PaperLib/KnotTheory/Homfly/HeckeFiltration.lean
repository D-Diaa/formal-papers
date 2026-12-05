module

public import PaperLib.KnotTheory.Braid.RibbonFramed
public import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.KnotTheory.Braid.HalfTwist
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Matsumoto Positive Braid Lifts, Cayley Reflection Distance, and Hecke Skein Filtrations

Matsumoto's reduced-word positive braid lift `TauCeti.BraidGroup.ofPerm` from `Equiv.Perm (Fin n)`
to `BraidGroup n`, the strand-inclusion permutation homomorphism `TauCeti.permStrandIncl`, Jones's
symmetric-group coset factorization in `Equiv.Perm (Fin (n + 2))`, the Cayley reflection distance
`TauCeti.permReflectionDist` and its orbit-count triangle inequality, and the reflection-distance
and word-length spanning filtrations in `(ℤ[X])[BraidGroup (n + 1)]` modulo
`TauCeti.BraidGroup.heckeSkein (ℤ[X]) Polynomial.X (n + 1)`.

## Main declarations

- `TauCeti.permStrandIncl`, `TauCeti.length_permStrandIncl`, `TauCeti.orbitCount_permStrandIncl`,
  `TauCeti.permHom_strandIncl`: group homomorphism extending `Equiv.Perm (Fin (n + 1))` to
  `Equiv.Perm (Fin (n + 2))` by fixing `Fin.last (n + 1)`, preserving Coxeter length and adding one
  cycle orbit.
- `TauCeti.BraidGroup.ofPerm`, `TauCeti.BraidGroup.ofPerm_wordProd`,
  `TauCeti.BraidGroup.permHom_ofPerm`, `TauCeti.BraidGroup.writhe_ofPerm`,
  `TauCeti.BraidGroup.exists_positive_braidWord_ofPerm`,
  `TauCeti.BraidGroup.ofPerm_mul_of_length_add`,
  `TauCeti.BraidGroup.ofPerm_mul_sigma_of_not_isRightDescent`,
  `TauCeti.BraidGroup.ofPerm_mul_sigma_inv_of_isRightDescent`,
  `TauCeti.BraidGroup.strandIncl_ofPerm`, `TauCeti.BraidGroup.ofPerm_coset_factorization`:
  Matsumoto's positive permutation braid lift and Jones's symmetric-group coset factorization.
- `TauCeti.permReflectionDist`, `TauCeti.permReflectionDist_self`,
  `TauCeti.permReflectionDist_mul_right_same`, `TauCeti.permReflectionDist_mul_swap_right_le`,
  `TauCeti.permReflectionDist_triangle`,
  `TauCeti.orbitCount_le_orbitCount_add_permReflectionDist`: Cayley reflection distance on
  `Equiv.Perm (Fin (n + 1))` and its metric and orbit-count inequalities.
- `TauCeti.BraidGroup.reflectionFiltration`,
  `TauCeti.BraidGroup.single_mem_reflectionFiltration_sup_heckeSkein`: reflection-distance
  `ℤ[X]`-submodule filtration in `(ℤ[X])[BraidGroup (n + 1)]` modulo the Hecke skein ideal.
- `TauCeti.BraidGroup.wordLengthFiltration`,
  `TauCeti.BraidGroup.mul_single_sigma_mem_wordLengthFiltration_sup_heckeSkein`,
  `TauCeti.BraidGroup.mul_single_sigma_inv_mem_wordLengthFiltration_sup_heckeSkein`,
  `TauCeti.BraidWord.single_toBraid_mem_wordLengthFiltration_sup_heckeSkein`,
  `TauCeti.BraidGroup.single_ofPerm_mul_ofPerm_mem_wordLengthFiltration_sup_heckeSkein`:
  word-length `ℤ`-submodule filtration in `(ℤ[X])[BraidGroup (n + 1)]` modulo the Hecke skein ideal.
-/

public noncomputable section

open scoped MonoidAlgebra Polynomial

namespace TauCeti

/-! ### 1. Strand-inclusion extension on finite symmetric groups -/

section PermStrandIncl

variable {n : ℕ}

/-- Group homomorphism extending a permutation of `Fin (n + 1)` to `Fin (n + 2)` along
`Fin.castSuccEmb`, fixing `Fin.last (n + 1)`. -/
def permStrandIncl : Equiv.Perm (Fin (n + 1)) →* Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb

/-- Defining equation for `TauCeti.permStrandIncl`. -/
theorem permStrandIncl_def :
    (permStrandIncl (n := n)) = Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb := (rfl)

/-- On the first `n + 1` strands `i.castSucc`, `permStrandIncl u` acts as `u`. -/
@[simp, grind =] theorem permStrandIncl_apply_castSucc (u : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : permStrandIncl u i.castSucc = (u i).castSucc :=
  Equiv.Perm.viaEmbedding_apply u Fin.castSuccEmb i

/-- `permStrandIncl u` fixes the added last strand `Fin.last (n + 1)`. -/
@[simp, grind =] theorem permStrandIncl_apply_last (u : Equiv.Perm (Fin (n + 1))) :
    permStrandIncl u (Fin.last (n + 1)) = Fin.last (n + 1) :=
  Equiv.Perm.viaEmbedding_apply_of_notMem u Fin.castSuccEmb (Fin.last (n + 1)) <| by
    rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi

/-- Extending permutations by fixing `Fin.last (n + 1)` is injective. -/
theorem permStrandIncl_injective : Function.Injective (permStrandIncl (n := n)) :=
  Equiv.Perm.viaEmbeddingHom_injective Fin.castSuccEmb

/-- Every permutation of `Fin (n + 2)` fixing `Fin.last (n + 1)` lies in the image of
`TauCeti.permStrandIncl`. -/
theorem exists_permStrandIncl_eq_of_apply_last {w : Equiv.Perm (Fin (n + 2))}
    (hw : w (Fin.last (n + 1)) = Fin.last (n + 1)) :
    ∃ u : Equiv.Perm (Fin (n + 1)), permStrandIncl u = w := by
  let σ : Equiv.Perm (Option (Fin (n + 1))) := finSuccEquivLast.permCongr w
  have hnone : σ none = none := by simp [σ, hw]
  let u : Equiv.Perm (Fin (n + 1)) := Equiv.removeNone σ
  have hu : u.optionCongr = σ := by
    rw [map_equiv_removeNone, hnone, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  refine ⟨u, Equiv.ext fun x ↦ Fin.lastCases (by rw [permStrandIncl_apply_last, hw]) (fun i ↦ ?_) x⟩
  exact finSuccEquivLast.injective (by simpa [σ] using Equiv.congr_fun hu (some i))

/-- A permutation of `Fin (n + 2)` lies in the image of `permStrandIncl` if and only if it fixes
`Fin.last (n + 1)`. -/
@[simp] theorem exists_permStrandIncl_eq_iff {w : Equiv.Perm (Fin (n + 2))} :
    (∃ u : Equiv.Perm (Fin (n + 1)), permStrandIncl u = w) ↔
      w (Fin.last (n + 1)) = Fin.last (n + 1) :=
  ⟨by rintro ⟨u, rfl⟩; exact permStrandIncl_apply_last u, exists_permStrandIncl_eq_of_apply_last⟩

/-- A permutation of `Fin (n + 2)` belongs to `Set.range permStrandIncl` if and only if it fixes
`Fin.last (n + 1)`. -/
theorem mem_range_permStrandIncl_iff {w : Equiv.Perm (Fin (n + 2))} :
    w ∈ Set.range (permStrandIncl (n := n)) ↔ w (Fin.last (n + 1)) = Fin.last (n + 1) :=
  exists_permStrandIncl_eq_iff

/-- `permStrandIncl` maps the adjacent transposition at `i` to the adjacent transposition at
`i.castSucc`. -/
@[simp, grind =] theorem permStrandIncl_transposition (i : Fin n) :
    permStrandIncl (BraidGroup.transposition (n := n + 1) i) =
      BraidGroup.transposition (n := n + 2) i.castSucc := by
  ext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · rw [permStrandIncl_apply_last, BraidGroup.transposition_eq_swap_castSucc_succ,
      Fin.succ_castSucc, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last _).symm]
  · rw [permStrandIncl_apply_castSucc, BraidGroup.transposition_eq_swap_castSucc_succ,
      BraidGroup.transposition_eq_swap_castSucc_succ, Fin.succ_castSucc,
      (Fin.castSucc_injective (n + 1)).map_swap]

/-- Adding an uncrossed top strand intertwines `BraidGroup.permHom` with `permStrandIncl`. -/
@[simp, grind =] theorem permHom_strandIncl (b : BraidGroup (n + 1)) :
    BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) =
      permStrandIncl (BraidGroup.permHom (n + 1) b) := by
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [BraidGroup.permHom_strandIncl_last, permStrandIncl_apply_last]
  · rw [BraidGroup.permHom_strandIncl_castSucc, permStrandIncl_apply_castSucc]

private theorem permStrandIncl_coxeterMatrix (i j : Fin n) :
    CoxeterMatrix.A (n + 1 - 1) i j =
      CoxeterMatrix.A (n + 2 - 1) (i.castSucc : Fin (n + 1)) (j.castSucc : Fin (n + 1)) := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixA_eq_coxeterMatrixAInfty,
    Fin.val_castSucc, Fin.val_castSucc]

private theorem permStrandIncl_eq_parabolicHom :
    (permStrandIncl (n := n)) =
      (permCoxeterSystem (n + 1)).parabolicHom (permCoxeterSystem (n + 2))
        permStrandIncl_coxeterMatrix :=
  (permCoxeterSystem (n + 1)).ext_simple fun i ↦ by
    rw [CoxeterSystem.parabolicHom_simple, permCoxeterSystem_simple, permCoxeterSystem_simple,
      permStrandIncl_transposition]

/-- `permStrandIncl` maps the Coxeter word product of `ω` to that of `ω.map Fin.castSucc`. -/
theorem permStrandIncl_wordProd (ω : List (Fin n)) :
    permStrandIncl ((permCoxeterSystem (n + 1)).wordProd ω) =
      (permCoxeterSystem (n + 2)).wordProd (ω.map Fin.castSucc) := by
  rw [permStrandIncl_eq_parabolicHom, CoxeterSystem.parabolicHom_wordProd]

/-- Mapping a Coxeter word along `Fin.castSucc` preserves reducedness. -/
theorem isReduced_map_castSucc_iff {ω : List (Fin n)} :
    (permCoxeterSystem (n + 2)).IsReduced (ω.map Fin.castSucc) ↔
      (permCoxeterSystem (n + 1)).IsReduced ω :=
  (permCoxeterSystem (n + 1)).isReduced_map_iff (cs' := permCoxeterSystem (n + 2))
    permStrandIncl_coxeterMatrix

/-- `permStrandIncl` preserves Coxeter length (number of inversions). -/
@[simp, grind =] theorem length_permStrandIncl (u : Equiv.Perm (Fin (n + 1))) :
    (permCoxeterSystem (n + 2)).length (B := Fin (n + 1)) (permStrandIncl u) =
      (permCoxeterSystem (n + 1)).length (B := Fin n) u := by
  rw [permStrandIncl_eq_parabolicHom]
  exact (permCoxeterSystem (n + 1)).length_parabolicHom (cs' := permCoxeterSystem (n + 2))
    permStrandIncl_coxeterMatrix u

/-- Extending a permutation by fixing `Fin.last (n + 1)` adds one cycle orbit. -/
@[simp, grind =] theorem orbitCount_permStrandIncl (u : Equiv.Perm (Fin (n + 1))) :
    orbitCount (permStrandIncl u) = orbitCount u + 1 :=
  (orbitCount_add_one_eq_of_semiconj
    (f := (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) (p := Fin.last (n + 1))
    (σ := u) (τ := permStrandIncl u) (Fin.castSucc_injective _) (fun i ↦ Fin.castSucc_ne_last i)
    (fun _ hy ↦ Fin.eq_castSucc_of_ne_last hy)
    fun i ↦ (permStrandIncl_apply_castSucc u i).symm).symm

end PermStrandIncl

/-! ### 2. Matsumoto's positive permutation braid lift and Jones's coset factorization -/

namespace BraidGroup

section OfPerm

variable {n : ℕ}

/-- The elementary Artin generators `BraidGroup.sigma` satisfy the type-`A` Coxeter braid
relations. -/
theorem prod_map_sigma_braidWord (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map (sigma (n := n))).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map (sigma (n := n))).prod := by
  simpa only [funext (sigma_eq_gen (n := n))] using
    ArtinGroup.prod_map_gen_braidWord (CoxeterMatrix.A (n - 1)) i j

/-- Matsumoto's positive permutation braid lift: for `w : Equiv.Perm (Fin n)`, `ofPerm w` is the
product of the elementary positive braids `sigma i` along any reduced Coxeter word for `w`. -/
def ofPerm (w : Equiv.Perm (Fin n)) : BraidGroup n :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (sigma (n := n))
    prod_map_sigma_braidWord).exists.choose w

/-- Defining equation for `TauCeti.BraidGroup.ofPerm` via `TauCeti.existsUnique_reducedWordLift`. -/
theorem ofPerm_def (w : Equiv.Perm (Fin n)) :
    ofPerm w = (existsUnique_reducedWordLift (permCoxeterSystem n) (sigma (n := n))
      prod_map_sigma_braidWord).exists.choose w := (rfl)

/-- Evaluating `ofPerm` on the Coxeter word product of any reduced expression `ω` yields the
product of the corresponding positive Artin generators `sigma i`. -/
theorem ofPerm_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    ofPerm ((permCoxeterSystem n).wordProd ω) = (ω.map (sigma (n := n))).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (sigma (n := n))
    prod_map_sigma_braidWord).exists.choose_spec ω hω

/-- Uniqueness of Matsumoto's positive braid lift: any map agreeing with `(ω.map sigma).prod` on all
reduced words equals `ofPerm`. -/
theorem eq_ofPerm_of_forall_isReduced {F : Equiv.Perm (Fin n) → BraidGroup n}
    (hF : ∀ ω : List (Fin (n - 1)), (permCoxeterSystem n).IsReduced ω →
      F ((permCoxeterSystem n).wordProd ω) = (ω.map (sigma (n := n))).prod) :
    F = ofPerm (n := n) :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (sigma (n := n))
    prod_map_sigma_braidWord).unique hF fun _ ↦ ofPerm_wordProd

/-- Matsumoto's positive braid lift sends the identity permutation to `1`. -/
@[simp, grind =] theorem ofPerm_one : ofPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  simpa using ofPerm_wordProd (n := n) (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- Matsumoto's positive braid lift sends the adjacent transposition `transposition i` to
`sigma i`. -/
@[simp, grind =] theorem ofPerm_transposition (i : Fin (n - 1)) :
    ofPerm (transposition i) = sigma i := by
  have hred : (permCoxeterSystem n).IsReduced [i] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple,
      List.length_singleton]
  simpa using ofPerm_wordProd hred

/-- `permHom n` is a left inverse to Matsumoto's positive braid lift `ofPerm`. -/
@[simp, grind =] theorem permHom_ofPerm (w : Equiv.Perm (Fin n)) : permHom n (ofPerm w) = w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [ofPerm_wordProd hω, map_list_prod, List.map_map, permCoxeterSystem_wordProd]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ permHom_sigma i)

/-- Matsumoto's positive permutation braid lift is injective, with left inverse `permHom n`. -/
theorem ofPerm_injective : Function.Injective (ofPerm (n := n)) :=
  Function.LeftInverse.injective permHom_ofPerm

/-- Two positive permutation braids `ofPerm v` and `ofPerm w` coincide if and only if `v = w`. -/
@[simp, grind =] theorem ofPerm_eq_iff {v w : Equiv.Perm (Fin n)} :
    ofPerm v = ofPerm w ↔ v = w := ofPerm_injective.eq_iff

/-- A positive permutation braid `ofPerm w` is trivial if and only if `w = 1`. -/
@[simp, grind =] theorem ofPerm_eq_one_iff {w : Equiv.Perm (Fin n)} :
    ofPerm w = 1 ↔ w = 1 := by rw [← ofPerm_one, ofPerm_eq_iff]

/-- Non-vacuity witness on two strands: the Matsumoto lift of the adjacent transposition in
`Equiv.Perm (Fin 2)` is nontrivial in `BraidGroup 2`. -/
theorem ofPerm_transposition_zero_ne_one :
    ofPerm (transposition (0 : Fin 1)) ≠ (1 : BraidGroup 2) := by
  rw [ofPerm_transposition]; exact sigma_ne_one (n := 2) (0 : Fin 1)

private theorem writhe_prod_map_sigma (ω : List (Fin (n - 1))) :
    PaperLib.BraidGroup.writhe ((ω.map (sigma (n := n))).prod) = ω.length := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, PaperLib.BraidGroup.writhe_mul,
      PaperLib.BraidGroup.writhe_sigma, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm]

/-- The crossing writhe of `ofPerm w` equals the Coxeter length of `w`. -/
@[simp, grind =] theorem writhe_ofPerm (w : Equiv.Perm (Fin n)) :
    PaperLib.BraidGroup.writhe (ofPerm w) = ((permCoxeterSystem n).length w : ℤ) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [ofPerm_wordProd hω, hω.eq, writhe_prod_map_sigma]

/-- The closed-braid component count of `ofPerm w` equals the cycle count `orbitCount w`. -/
@[simp, grind =] theorem componentCount_ofPerm (w : Equiv.Perm (Fin (n + 1))) :
    MarkovBraid.componentCount ⟨n, ofPerm w⟩ = orbitCount w := by
  rw [MarkovBraid.componentCount_eq_orbitCount, permHom_ofPerm]

private theorem toBraid_map_pos (ω : List (Fin (n - 1))) :
    BraidWord.toBraid (ω.map fun i ↦ (i, (1 : ℤˣ))) = (ω.map (sigma (n := n))).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, BraidWord.toBraid_cons, Units.val_one, zpow_one, ih, List.map_cons,
      List.prod_cons]

/-- Every Matsumoto lift `ofPerm w` is represented by a positive braid word whose length equals the
Coxeter length of `w`. -/
theorem exists_positive_braidWord_ofPerm (w : Equiv.Perm (Fin n)) :
    ∃ u : BraidWord n,
      u.IsPositive ∧ u.length = (permCoxeterSystem n).length w ∧ u.toBraid = ofPerm w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  refine ⟨ω.map fun i ↦ (i, (1 : ℤˣ)), ?_, by rw [List.length_map, hω.eq], ?_⟩
  · rw [BraidWord.isPositive_iff]
    rintro ⟨a, b⟩ hab; obtain ⟨i, -, h⟩ := List.mem_map.mp hab; exact (Prod.mk.inj h).2.symm
  · rw [toBraid_map_pos, ofPerm_wordProd hω]

/-- Length-additivity for Matsumoto lifts: when `(permCoxeterSystem n).length (v * w)` equals the
sum of the lengths of `v` and `w`, `ofPerm v * ofPerm w = ofPerm (v * w)`. -/
theorem ofPerm_mul_of_length_add {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    ofPerm v * ofPerm w = ofPerm (v * w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  obtain ⟨ω', hω', rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hred : (permCoxeterSystem n).IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, h, hω.eq, hω'.eq,
      List.length_append]
  rw [← CoxeterSystem.wordProd_append, ofPerm_wordProd hω, ofPerm_wordProd hω',
    ofPerm_wordProd hred, List.map_append, List.prod_append]

/-- Right multiplication of `ofPerm w` by `sigma i` when `i` is not a right descent of `w` yields
`ofPerm (w * transposition i)`. -/
theorem ofPerm_mul_sigma_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬ (permCoxeterSystem n).IsRightDescent w i) :
    ofPerm w * sigma i = ofPerm (w * transposition i) := by
  rw [← ofPerm_transposition, ← permCoxeterSystem_simple, ofPerm_mul_of_length_add]
  rw [(permCoxeterSystem n).not_isRightDescent_iff.mp h, CoxeterSystem.length_simple]

/-- Right multiplication of `ofPerm w` by `(sigma i)⁻¹` when `i` is a right descent of `w` yields
`ofPerm (w * transposition i)`. -/
theorem ofPerm_mul_sigma_inv_of_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) :
    ofPerm w * (sigma i)⁻¹ = ofPerm (w * transposition i) := by
  have hnot : ¬ (permCoxeterSystem n).IsRightDescent (w * transposition i) i := by
    rw [← permCoxeterSystem_simple]
    exact (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp h
  have hmul := ofPerm_mul_sigma_of_not_isRightDescent hnot
  rw [mul_transposition_mul_self] at hmul
  exact (eq_mul_inv_of_mul_eq hmul).symm

/-- `BraidGroup.strandIncl` intertwines `ofPerm` with `permStrandIncl`. -/
@[simp, grind =] theorem strandIncl_ofPerm (u : Equiv.Perm (Fin (n + 1))) :
    strandIncl (ofPerm u) = ofPerm (permStrandIncl u) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem (n + 1)).exists_isReduced u
  rw [permStrandIncl_wordProd, ofPerm_wordProd hω,
    ofPerm_wordProd (isReduced_map_castSucc_iff.mpr hω), map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ strandIncl_sigma i)

end OfPerm

/-! ### 3. Descending coset representatives and Jones's symmetric-group coset factorization -/

section CosetFactorization
private def descCosetPerm : (m : ℕ) → Fin (m + 1) → Equiv.Perm (Fin (m + 1))
  | 0, _ => 1
  | m + 1, r =>
    if h : r.val < m + 1 then
      transposition (n := m + 2) (Fin.last m) * permStrandIncl (descCosetPerm m ⟨r.val, h⟩)
    else 1

private theorem descCosetPerm_last (m : ℕ) : descCosetPerm m (Fin.last m) = 1 := by
  cases m <;> simp [descCosetPerm]

private theorem descCosetPerm_castSucc (m : ℕ) (j : Fin (m + 1)) :
    descCosetPerm (m + 1) j.castSucc =
      transposition (n := m + 2) (Fin.last m) * permStrandIncl (descCosetPerm m j) := by
  simp [descCosetPerm, j.isLt]

private theorem descCosetPerm_apply_self :
    ∀ (m : ℕ) (r : Fin (m + 1)), descCosetPerm m r r = Fin.last m
  | 0, _ => Fin.ext (by omega)
  | m + 1, r => Fin.lastCases (by simp [descCosetPerm_last]) (fun j ↦ by
      rw [descCosetPerm_castSucc, Equiv.Perm.mul_apply, permStrandIncl_apply_castSucc,
        descCosetPerm_apply_self m j, transposition_eq_swap_castSucc_succ, Fin.succ_last,
        Equiv.swap_apply_left]) r

private theorem descCosetPerm_apply_succAbove :
    ∀ (m : ℕ) (r : Fin (m + 1)) (x : Fin m), descCosetPerm m r (r.succAbove x) = x.castSucc
  | 0, _, x => x.elim0
  | m + 1, r, x => Fin.lastCases
      (by rw [descCosetPerm_last, Fin.succAbove_last_apply, Equiv.Perm.one_apply])
      (fun j ↦ Fin.lastCases
        (by rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)),
              Fin.succ_last, descCosetPerm_castSucc, Equiv.Perm.mul_apply,
              permStrandIncl_apply_last, transposition_eq_swap_castSucc_succ, Fin.succ_last,
              Equiv.swap_apply_right])
        (fun y ↦ by
          have hne : y.castSucc.castSucc ≠ (Fin.last m).castSucc :=
            (Fin.castSucc_injective (m + 1)).ne (Fin.castSucc_ne_last y)
          rw [Fin.castSucc_succAbove_castSucc, descCosetPerm_castSucc, Equiv.Perm.mul_apply,
            permStrandIncl_apply_castSucc, descCosetPerm_apply_succAbove m j y,
            transposition_eq_swap_castSucc_succ, Fin.succ_last,
            Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _)]) x) r

private theorem length_permStrandIncl_mul_descCosetPerm {n : ℕ}
    (u : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 2)) :
    (permCoxeterSystem (n + 2)).length (permStrandIncl u * descCosetPerm (n + 1) r) =
      (permCoxeterSystem (n + 1)).length u + ((n + 1) - r.val) := by
  set σ := permStrandIncl u * descCosetPerm (n + 1) r
  have hσr : σ r = Fin.last (n + 1) := by
    rw [Equiv.Perm.mul_apply, descCosetPerm_apply_self, permStrandIncl_apply_last]
  have hσs : σ ∘ r.succAbove = Fin.castSucc ∘ u := by
    ext x; rw [Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply,
      descCosetPerm_apply_succAbove, permStrandIncl_apply_castSucc]
  have hinv_sub : (Finset.univ.inversions (σ ∘ r.succAbove)).card =
      (Finset.univ.inversions u).card := by
    rw [hσs]; congr 1; ext ⟨a, b⟩; simp [Finset.mem_inversions]
  have hright : (Finset.univ.filter fun j : Fin (n + 2) ↦ r < j ∧ σ j < σ r).card =
      (n + 1) - r.val := by
    have hfilt : (Finset.univ.filter fun j : Fin (n + 2) ↦ r < j ∧ σ j < σ r) = Finset.Ioi r := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, hσr,
        and_iff_left_iff_imp]
      exact fun hrj ↦ lt_of_le_of_ne (Fin.le_last _) fun hlast ↦
        hrj.ne (σ.injective (hσr.trans hlast.symm))
    rw [hfilt, Fin.card_Ioi]; omega
  have hleft : (Finset.univ.filter fun i : Fin (n + 2) ↦ i < r ∧ σ r < σ i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨_, hlt⟩; rw [hσr] at hlt; exact (not_lt.mpr (Fin.le_last _)) hlt
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    ← Finset.inversions_univ, ← Finset.inversions_univ,
    Finset.card_univ_inversions_eq_comp_succAbove σ r, hinv_sub, hright, hleft, add_zero]

private theorem length_descCosetPerm :
    ∀ (m : ℕ) (r : Fin (m + 1)), (permCoxeterSystem (m + 1)).length (descCosetPerm m r) = m - r.val
  | 0, _ => by simp [descCosetPerm]
  | n + 1, r => by
    simpa using length_permStrandIncl_mul_descCosetPerm (1 : Equiv.Perm (Fin (n + 1))) r

private theorem ofPerm_descCosetPerm_castSucc {n : ℕ} (j : Fin (n + 1)) :
    ofPerm (descCosetPerm (n + 1) j.castSucc) =
      sigma (n := n + 2) (Fin.last n) * strandIncl (ofPerm (descCosetPerm n j)) := by
  have hlen : (permCoxeterSystem (n + 2)).length
        (transposition (n := n + 2) (Fin.last n) * permStrandIncl (descCosetPerm n j)) =
      (permCoxeterSystem (n + 2)).length (transposition (n := n + 2) (Fin.last n)) +
        (permCoxeterSystem (n + 2)).length (permStrandIncl (descCosetPerm n j)) := by
    have hlhs := length_descCosetPerm (n + 1) j.castSucc
    rw [descCosetPerm_castSucc] at hlhs
    have h1 : (permCoxeterSystem (n + 2)).length (transposition (n := n + 2) (Fin.last n)) = 1 := by
      rw [← permCoxeterSystem_simple, CoxeterSystem.length_simple]
    rw [hlhs, h1, length_permStrandIncl, length_descCosetPerm, Fin.val_castSucc]
    have := j.isLt; omega
  rw [descCosetPerm_castSucc, ← ofPerm_mul_of_length_add hlen, ofPerm_transposition,
    strandIncl_ofPerm]

/-- If `w : Equiv.Perm (Fin (n + 2))` fixes `Fin.last (n + 1)`, then `w` lifts via
`strandIncl (ofPerm u)` for `u : Equiv.Perm (Fin (n + 1))` of the same Coxeter length and with
`orbitCount w = orbitCount u + 1`. -/
theorem exists_ofPerm_eq_strandIncl_of_apply_last {n : ℕ} {w : Equiv.Perm (Fin (n + 2))}
    (hw : w (Fin.last (n + 1)) = Fin.last (n + 1)) :
    ∃ u : Equiv.Perm (Fin (n + 1)),
      permStrandIncl u = w ∧
        ofPerm w = strandIncl (ofPerm u) ∧
        (permCoxeterSystem (n + 2)).length w = (permCoxeterSystem (n + 1)).length u ∧
        orbitCount w = orbitCount u + 1 := by
  obtain ⟨u, rfl⟩ := exists_permStrandIncl_eq_of_apply_last hw
  exact ⟨u, rfl, (strandIncl_ofPerm u).symm, length_permStrandIncl u, orbitCount_permStrandIncl u⟩

/-- If `w : Equiv.Perm (Fin (n + 2))` moves `Fin.last (n + 1)`, then `ofPerm w` factors as
`strandIncl (ofPerm u) * sigma (Fin.last n) * strandIncl (ofPerm v)` with additive Coxeter lengths
and closure component count `MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩`. -/
theorem exists_ofPerm_factorization_of_apply_last_ne {n : ℕ} {w : Equiv.Perm (Fin (n + 2))}
    (hw : w (Fin.last (n + 1)) ≠ Fin.last (n + 1)) :
    ∃ u v : Equiv.Perm (Fin (n + 1)),
      ofPerm w =
        strandIncl (ofPerm u) * sigma (n := n + 2) (Fin.last n) * strandIncl (ofPerm v) ∧
      (permCoxeterSystem (n + 2)).length w =
        (permCoxeterSystem (n + 1)).length u + 1 + (permCoxeterSystem (n + 1)).length v ∧
      orbitCount w = MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩ := by
  have hr_ne : w⁻¹ (Fin.last (n + 1)) ≠ Fin.last (n + 1) := fun h ↦
    hw (by simpa using congrArg w h.symm)
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hr_ne
  have hfix : (w * (descCosetPerm (n + 1) j.castSucc)⁻¹) (Fin.last (n + 1)) = Fin.last (n + 1) := by
    have hcinv : (descCosetPerm (n + 1) j.castSucc)⁻¹ (Fin.last (n + 1)) = j.castSucc :=
      (descCosetPerm (n + 1) j.castSucc).injective (by simp [descCosetPerm_apply_self])
    rw [Equiv.Perm.mul_apply, hcinv, hj]; simp
  obtain ⟨u, hu⟩ := exists_permStrandIncl_eq_of_apply_last hfix
  have hw_eq : w = permStrandIncl u * descCosetPerm (n + 1) j.castSucc :=
    eq_mul_of_mul_inv_eq hu.symm
  let v : Equiv.Perm (Fin (n + 1)) := descCosetPerm n j
  have hlen_add : (permCoxeterSystem (n + 2)).length
        (permStrandIncl u * descCosetPerm (n + 1) j.castSucc) =
      (permCoxeterSystem (n + 2)).length (permStrandIncl u) +
        (permCoxeterSystem (n + 2)).length (descCosetPerm (n + 1) j.castSucc) := by
    rw [length_permStrandIncl_mul_descCosetPerm, length_permStrandIncl, length_descCosetPerm]
  have hofPerm : ofPerm w =
      strandIncl (ofPerm u) * sigma (n := n + 2) (Fin.last n) * strandIncl (ofPerm v) := by
    rw [hw_eq, ← ofPerm_mul_of_length_add hlen_add, ← strandIncl_ofPerm,
      ofPerm_descCosetPerm_castSucc, mul_assoc]
  have hlen : (permCoxeterSystem (n + 2)).length w =
      (permCoxeterSystem (n + 1)).length u + 1 + (permCoxeterSystem (n + 1)).length v := by
    have hv : (permCoxeterSystem (n + 1)).length v = n - j.val := length_descCosetPerm n j
    rw [hw_eq, length_permStrandIncl_mul_descCosetPerm, Fin.val_castSucc]; have := j.isLt; omega
  have horb : orbitCount w = MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩ := by
    calc orbitCount w
        = MarkovBraid.componentCount ⟨n + 1, ofPerm w⟩ := (componentCount_ofPerm w).symm
      _ = MarkovBraid.componentCount
            ⟨n + 1, strandIncl (ofPerm u) * sigma (Fin.last n) ^ ((1 : ℤˣ) : ℤ) *
              strandIncl (ofPerm v)⟩ := by rw [Units.val_one, zpow_one, ← hofPerm]
      _ = MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩ :=
          (PaperLib.MarkovBraid.markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl
            (ofPerm u) (ofPerm v) 1).componentCount_eq
  exact ⟨u, v, hofPerm, hlen, horb⟩

/-- **Jones's symmetric-group coset factorization**: for every `w : Equiv.Perm (Fin (n + 2))`,
either `w` fixes `Fin.last (n + 1)` and `ofPerm w = strandIncl (ofPerm u)` with equal Coxeter
length and `orbitCount w = orbitCount u + 1`, or `w` moves `Fin.last (n + 1)` and
`ofPerm w = strandIncl (ofPerm u) * sigma (Fin.last n) * strandIncl (ofPerm v)` with
`length w = length u + 1 + length v` and
`orbitCount w = MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩`. -/
theorem ofPerm_coset_factorization {n : ℕ} (w : Equiv.Perm (Fin (n + 2))) :
    (w (Fin.last (n + 1)) = Fin.last (n + 1) ∧
      ∃ u : Equiv.Perm (Fin (n + 1)),
        ofPerm w = strandIncl (ofPerm u) ∧
          (permCoxeterSystem (n + 2)).length w = (permCoxeterSystem (n + 1)).length u ∧
          orbitCount w = orbitCount u + 1) ∨
    (w (Fin.last (n + 1)) ≠ Fin.last (n + 1) ∧
      ∃ u v : Equiv.Perm (Fin (n + 1)),
        ofPerm w =
          strandIncl (ofPerm u) * sigma (n := n + 2) (Fin.last n) * strandIncl (ofPerm v) ∧
        (permCoxeterSystem (n + 2)).length w =
          (permCoxeterSystem (n + 1)).length u + 1 + (permCoxeterSystem (n + 1)).length v ∧
        orbitCount w = MarkovBraid.componentCount ⟨n, ofPerm v * ofPerm u⟩) := by
  by_cases hw : w (Fin.last (n + 1)) = Fin.last (n + 1)
  · obtain ⟨u, -, hof, hlen, horb⟩ := exists_ofPerm_eq_strandIncl_of_apply_last hw
    exact Or.inl ⟨hw, u, hof, hlen, horb⟩
  · exact Or.inr ⟨hw, exists_ofPerm_factorization_of_apply_last_ne hw⟩

end CosetFactorization

end BraidGroup

/-! ### 4. Cayley reflection distance on finite symmetric groups -/

section PermReflectionDist

variable {n : ℕ}

/-- The Cayley reflection distance `d(w, π) = (n + 1) - orbitCount (w * π⁻¹)` between two
permutations of `Fin (n + 1)`. -/
def permReflectionDist (w π : Equiv.Perm (Fin (n + 1))) : ℕ := (n + 1) - orbitCount (w * π⁻¹)

/-- Defining equation for `TauCeti.permReflectionDist`. -/
theorem permReflectionDist_def (w π : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist w π = (n + 1) - orbitCount (w * π⁻¹) := (rfl)

/-- Exact additive decomposition `orbitCount (w * π⁻¹) + permReflectionDist w π = n + 1`, showing
that the natural-number subtraction in `permReflectionDist` never truncates. -/
theorem orbitCount_mul_inv_add_permReflectionDist (w π : Equiv.Perm (Fin (n + 1))) :
    orbitCount (w * π⁻¹) + permReflectionDist w π = n + 1 := by
  have hcard : Nat.card (Fin (n + 1)) = n + 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : orbitCount (w * π⁻¹) ≤ n + 1 := (w * π⁻¹).orbitCount_le_card.trans_eq hcard
  rw [permReflectionDist_def]; omega

/-- On `Fin (n + 1)`, the Cayley reflection distance never exceeds `n`. -/
theorem permReflectionDist_le (w π : Equiv.Perm (Fin (n + 1))) : permReflectionDist w π ≤ n := by
  have hpos : 0 < orbitCount (w * π⁻¹) := Equiv.Perm.orbitCount_pos (w * π⁻¹)
  have hsum := orbitCount_mul_inv_add_permReflectionDist w π; omega

/-- The Cayley reflection distance from a permutation to itself is `0`. -/
@[simp, grind =] theorem permReflectionDist_self (π : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist π π = 0 := by
  rw [permReflectionDist_def, mul_inv_cancel, orbitCount_one, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.sub_self]

/-- The Cayley reflection distance vanishes if and only if the two permutations coincide. -/
@[simp, grind =] theorem permReflectionDist_eq_zero_iff {w π : Equiv.Perm (Fin (n + 1))} :
    permReflectionDist w π = 0 ↔ w = π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ permReflectionDist_self π⟩
  have hsum := orbitCount_mul_inv_add_permReflectionDist w π
  have hcard : Nat.card (Fin (n + 1)) = n + 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  by_contra hne
  have hlt := orbitCount_lt_card_of_ne_one (fun h1 : w * π⁻¹ = 1 ↦ hne (eq_of_mul_inv_eq_one h1))
  rw [hcard] at hlt; omega

/-- Symmetry of the Cayley reflection distance. -/
theorem permReflectionDist_comm (w π : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist w π = permReflectionDist π w := by
  have hinv : (π * w⁻¹)⁻¹ = w * π⁻¹ := by group
  rw [permReflectionDist_def, permReflectionDist_def, ← hinv, Equiv.Perm.orbitCount_inv]

/-- Right-invariance of the Cayley reflection distance. -/
@[simp, grind =] theorem permReflectionDist_mul_right_same (w π τ : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist (w * τ) (π * τ) = permReflectionDist w π := by
  have hmul : w * τ * (π * τ)⁻¹ = w * π⁻¹ := by group
  rw [permReflectionDist_def, permReflectionDist_def, hmul]

/-- Left-invariance of the Cayley reflection distance. -/
@[simp, grind =] theorem permReflectionDist_mul_left_same (τ w π : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist (τ * w) (τ * π) = permReflectionDist w π := by
  have hconj : τ * w * (τ * π)⁻¹ = τ * (w * π⁻¹) * τ⁻¹ := by group
  rw [permReflectionDist_def, permReflectionDist_def, hconj, orbitCount_conj]

/-- Non-vacuity witness on `Fin 2`: the adjacent transposition has Cayley reflection distance `1`
from the identity permutation. -/
theorem permReflectionDist_transposition_zero_one :
    permReflectionDist (BraidGroup.transposition (0 : Fin 1)) (1 : Equiv.Perm (Fin 2)) = 1 := by
  have hswap := orbitCount_swap_add_one (BraidGroup.strand_ne_strandSucc (n := 1 + 1) (0 : Fin 1))
  have hcard : Nat.card (Fin (1 + 1)) = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard] at hswap
  change (1 + 1) - orbitCount (BraidGroup.transposition (n := 1 + 1) (0 : Fin 1) * 1⁻¹) = 1
  rw [inv_one, mul_one, BraidGroup.transposition_eq_swap]; omega

/-- Multiplying the second argument on the right by any transposition increases the Cayley
reflection distance by at most `1`. -/
theorem permReflectionDist_mul_swap_right_le (w π : Equiv.Perm (Fin (n + 1)))
    {a b : Fin (n + 1)} :
    permReflectionDist w (π * Equiv.swap a b) ≤ permReflectionDist w π + 1 := by
  have hconj : Equiv.swap a b * π⁻¹ = π⁻¹ * Equiv.swap (π a) (π b) := by
    calc Equiv.swap a b * π⁻¹
        = π⁻¹ * (π * Equiv.swap a b) * π⁻¹ := by group
      _ = π⁻¹ * (Equiv.swap (π a) (π b) * π) * π⁻¹ := by rw [Equiv.mul_swap_eq_swap_mul]
      _ = π⁻¹ * Equiv.swap (π a) (π b) := by group
  have hprod : w * (π * Equiv.swap a b)⁻¹ = (w * π⁻¹) * Equiv.swap (π a) (π b) := by
    rw [mul_inv_rev, Equiv.swap_inv, mul_assoc, hconj, ← mul_assoc]
  have horb := (w * π⁻¹).orbitCount_le_orbitCount_mul_swap_add_one (π a) (π b)
  rw [← hprod] at horb
  have h₁ := orbitCount_mul_inv_add_permReflectionDist w (π * Equiv.swap a b)
  have h₂ := orbitCount_mul_inv_add_permReflectionDist w π; omega

/-- Multiplying the second argument on the right by an adjacent transposition increases the Cayley
reflection distance by at most `1`. -/
theorem permReflectionDist_mul_transposition_right_le (w π : Equiv.Perm (Fin (n + 1)))
    (i : Fin n) :
    permReflectionDist w (π * BraidGroup.transposition (n := n + 1) i) ≤
      permReflectionDist w π + 1 := by
  rw [BraidGroup.transposition_eq_swap]; exact permReflectionDist_mul_swap_right_le w π

/-- Triangle inequality for the Cayley reflection distance on `Equiv.Perm (Fin (n + 1))`. -/
theorem permReflectionDist_triangle (u w π : Equiv.Perm (Fin (n + 1))) :
    permReflectionDist u π ≤ permReflectionDist u w + permReflectionDist w π := by
  have htri := (u * π⁻¹).orbitCount_mul_add_orbitCount_le_orbitCount_add_card (π * w⁻¹)
  have hmul : u * π⁻¹ * (π * w⁻¹) = u * w⁻¹ := by group
  have hinv : (w * π⁻¹)⁻¹ = π * w⁻¹ := by group
  have hcard : Nat.card (Fin (n + 1)) = n + 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hmul, ← hinv, Equiv.Perm.orbitCount_inv, hcard] at htri
  have h₁ := orbitCount_mul_inv_add_permReflectionDist u π
  have h₂ := orbitCount_mul_inv_add_permReflectionDist u w
  have h₃ := orbitCount_mul_inv_add_permReflectionDist w π; omega

/-- **Orbit-count triangle inequality**: for all permutations `w, π` of `Fin (n + 1)`,
`orbitCount w ≤ orbitCount π + permReflectionDist w π`. -/
theorem orbitCount_le_orbitCount_add_permReflectionDist (w π : Equiv.Perm (Fin (n + 1))) :
    orbitCount w ≤ orbitCount π + permReflectionDist w π := by
  have htri := π.orbitCount_mul_add_orbitCount_le_orbitCount_add_card (w * π⁻¹)
  have hw : orbitCount (π * (w * π⁻¹)) = orbitCount w := by
    rw [orbitCount_mul_comm, inv_mul_cancel_right]
  have hcard : Nat.card (Fin (n + 1)) = n + 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hw, hcard] at htri
  have hsum := orbitCount_mul_inv_add_permReflectionDist w π; omega

end PermReflectionDist

/-! ### 5. Reflection-distance and word-length Hecke-skein filtrations -/

namespace BraidGroup

section ReflectionFiltration

variable {n : ℕ}

/-- The reflection-distance `ℤ[X]`-submodule filtration in `(ℤ[X])[BraidGroup (n + 1)]` indexed by
`π : Equiv.Perm (Fin (n + 1))`, spanned over `ℤ[X]` by
`X ^ permReflectionDist w π • single (ofPerm w) 1` for `w : Equiv.Perm (Fin (n + 1))`. -/
def reflectionFiltration (π : Equiv.Perm (Fin (n + 1))) :
    Submodule ℤ[X] (ℤ[X])[BraidGroup (n + 1)] :=
  Submodule.span ℤ[X]
    {(Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
        MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) | w : Equiv.Perm (Fin (n + 1))}

/-- Defining equation for `TauCeti.BraidGroup.reflectionFiltration`. -/
theorem reflectionFiltration_def (π : Equiv.Perm (Fin (n + 1))) :
    reflectionFiltration π =
      Submodule.span ℤ[X]
        {(Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
            MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) | w : Equiv.Perm (Fin (n + 1))} := (rfl)

/-- Universal property of `reflectionFiltration π` as a `ℤ[X]`-span. -/
theorem reflectionFiltration_le_iff {π : Equiv.Perm (Fin (n + 1))}
    {M : Submodule ℤ[X] (ℤ[X])[BraidGroup (n + 1)]} :
    reflectionFiltration π ≤ M ↔
      ∀ w : Equiv.Perm (Fin (n + 1)),
        (Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
          MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) ∈ M := by
  rw [reflectionFiltration_def, Submodule.span_le, Set.subset_def]
  exact ⟨fun h w ↦ h _ ⟨w, rfl⟩, by rintro h _ ⟨w, rfl⟩; exact h w⟩

/-- Every scaled Matsumoto generator `X ^ permReflectionDist w π • single (ofPerm w) 1` lies in
`reflectionFiltration π`. -/
theorem X_pow_permReflectionDist_smul_mem_reflectionFiltration
    (w π : Equiv.Perm (Fin (n + 1))) :
    (Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
        MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) ∈ reflectionFiltration π :=
  Submodule.subset_span ⟨w, rfl⟩

/-- Any power `X ^ d • single (ofPerm w) 1` with `permReflectionDist w π ≤ d` lies in
`reflectionFiltration π`. -/
theorem X_pow_smul_single_ofPerm_mem_reflectionFiltration
    {w π : Equiv.Perm (Fin (n + 1))} {d : ℕ} (hd : permReflectionDist w π ≤ d) :
    (Polynomial.X : ℤ[X]) ^ d • MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) ∈
      reflectionFiltration π := by
  have hsplit : (Polynomial.X : ℤ[X]) ^ d =
      (Polynomial.X : ℤ[X]) ^ (d - permReflectionDist w π) *
        (Polynomial.X : ℤ[X]) ^ permReflectionDist w π := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit, mul_smul]
  exact Submodule.smul_mem _ _ (X_pow_permReflectionDist_smul_mem_reflectionFiltration w π)

/-- At `w = π`, `single (ofPerm π) 1` lies in `reflectionFiltration π`. -/
theorem single_ofPerm_mem_reflectionFiltration (π : Equiv.Perm (Fin (n + 1))) :
    MonoidAlgebra.single (ofPerm π) (1 : ℤ[X]) ∈ reflectionFiltration π := by
  have h := X_pow_permReflectionDist_smul_mem_reflectionFiltration π π
  rwa [permReflectionDist_self, pow_zero, one_smul] at h

private theorem single_ofPerm_mul_sigma_eq_add_heckeRelator
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    MonoidAlgebra.single (ofPerm w * sigma (n := n + 1) i) (1 : ℤ[X]) =
      MonoidAlgebra.single (ofPerm w * (sigma (n := n + 1) i)⁻¹) (1 : ℤ[X]) +
        (Polynomial.X : ℤ[X]) • MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) +
        heckeRelator (ℤ[X]) Polynomial.X (ofPerm w) 1 i := by
  rw [heckeRelator_def, mul_one, mul_one, mul_one, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  abel

private theorem single_ofPerm_mul_sigma_inv_eq_sub_heckeRelator
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    MonoidAlgebra.single (ofPerm w * (sigma (n := n + 1) i)⁻¹) (1 : ℤ[X]) =
      MonoidAlgebra.single (ofPerm w * sigma (n := n + 1) i) (1 : ℤ[X]) -
        (Polynomial.X : ℤ[X]) • MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) -
        heckeRelator (ℤ[X]) Polynomial.X (ofPerm w) 1 i := by
  rw [heckeRelator_def, mul_one, mul_one, mul_one, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  abel

private theorem mul_single_mem_reflectionFiltration_sup_heckeSkein
    {π π' : Equiv.Perm (Fin (n + 1))} {b : BraidGroup (n + 1)}
    (hb : ∀ w : Equiv.Perm (Fin (n + 1)),
      (Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
        MonoidAlgebra.single (ofPerm w * b) (1 : ℤ[X]) ∈
          reflectionFiltration π' ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1))
    {x : (ℤ[X])[BraidGroup (n + 1)]}
    (hx : x ∈ reflectionFiltration π ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1)) :
    x * MonoidAlgebra.single b (1 : ℤ[X]) ∈
      reflectionFiltration π' ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1) := by
  have hle : reflectionFiltration π ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1) ≤
      (reflectionFiltration π' ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1)).comap
        (LinearMap.mulRight ℤ[X] (MonoidAlgebra.single b (1 : ℤ[X]))) := by
    refine sup_le (reflectionFiltration_le_iff.mpr fun w ↦ ?_) fun r hr ↦
      Submodule.mem_sup_right (mem_heckeSkein_mul (ℤ[X]) Polynomial.X hr _)
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, smul_mul_assoc,
      MonoidAlgebra.single_mul_single, one_mul]
    exact hb w
  exact hle hx

private theorem generator_mem_reflectionFiltration_mul_transposition
    (w π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    ((Polynomial.X : ℤ[X]) ^ permReflectionDist w π •
        MonoidAlgebra.single (ofPerm (w * transposition (n := n + 1) i)) (1 : ℤ[X]) ∈
      reflectionFiltration (π * transposition (n := n + 1) i)) ∧
    ((Polynomial.X : ℤ[X]) ^ (permReflectionDist w π + 1) •
        MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) ∈
      reflectionFiltration (π * transposition (n := n + 1) i)) := by
  refine ⟨?_, X_pow_smul_single_ofPerm_mem_reflectionFiltration
    (permReflectionDist_mul_transposition_right_le w π i)⟩
  have h := X_pow_permReflectionDist_smul_mem_reflectionFiltration
    (w * transposition (n := n + 1) i) (π * transposition (n := n + 1) i)
  rwa [permReflectionDist_mul_right_same] at h

/-- Right multiplication by `single (sigma i) 1` carries `reflectionFiltration π ⊔ heckeSkein` into
`reflectionFiltration (π * transposition i) ⊔ heckeSkein`. -/
theorem mul_single_sigma_mem_reflectionFiltration_sup_heckeSkein
    {π : Equiv.Perm (Fin (n + 1))} (i : Fin n) {x : (ℤ[X])[BraidGroup (n + 1)]}
    (hx : x ∈ reflectionFiltration π ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1)) :
    x * MonoidAlgebra.single (sigma (n := n + 1) i) (1 : ℤ[X]) ∈
      reflectionFiltration (π * transposition (n := n + 1) i) ⊔
        heckeSkein (ℤ[X]) Polynomial.X (n + 1) := by
  refine mul_single_mem_reflectionFiltration_sup_heckeSkein (fun w ↦ ?_) hx
  obtain ⟨h₁, h₂⟩ := generator_mem_reflectionFiltration_mul_transposition w π i
  by_cases hdesc : (permCoxeterSystem (n + 1)).IsRightDescent w i
  · rw [single_ofPerm_mul_sigma_eq_add_heckeRelator,
      ofPerm_mul_sigma_inv_of_isRightDescent hdesc, smul_add, smul_add, smul_smul, ← pow_succ]
    exact add_mem (add_mem (Submodule.mem_sup_left h₁) (Submodule.mem_sup_left h₂))
      (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (heckeRelator_mem_heckeSkein (ℤ[X]) Polynomial.X _ _ _)))
  · rw [ofPerm_mul_sigma_of_not_isRightDescent hdesc]; exact Submodule.mem_sup_left h₁

/-- Right multiplication by `single (sigma i)⁻¹ 1` carries `reflectionFiltration π ⊔ heckeSkein`
into `reflectionFiltration (π * transposition i) ⊔ heckeSkein`. -/
theorem mul_single_sigma_inv_mem_reflectionFiltration_sup_heckeSkein
    {π : Equiv.Perm (Fin (n + 1))} (i : Fin n) {x : (ℤ[X])[BraidGroup (n + 1)]}
    (hx : x ∈ reflectionFiltration π ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1)) :
    x * MonoidAlgebra.single (sigma (n := n + 1) i)⁻¹ (1 : ℤ[X]) ∈
      reflectionFiltration (π * transposition (n := n + 1) i) ⊔
        heckeSkein (ℤ[X]) Polynomial.X (n + 1) := by
  refine mul_single_mem_reflectionFiltration_sup_heckeSkein (fun w ↦ ?_) hx
  obtain ⟨h₁, h₂⟩ := generator_mem_reflectionFiltration_mul_transposition w π i
  by_cases hdesc : (permCoxeterSystem (n + 1)).IsRightDescent w i
  · rw [ofPerm_mul_sigma_inv_of_isRightDescent hdesc]; exact Submodule.mem_sup_left h₁
  · rw [single_ofPerm_mul_sigma_inv_eq_sub_heckeRelator,
      ofPerm_mul_sigma_of_not_isRightDescent hdesc, smul_sub, smul_sub, smul_smul, ← pow_succ]
    exact sub_mem (sub_mem (Submodule.mem_sup_left h₁) (Submodule.mem_sup_left h₂))
      (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (heckeRelator_mem_heckeSkein (ℤ[X]) Polynomial.X _ _ _)))

private theorem single_toBraid_mem_reflectionFiltration_sup_heckeSkein (u : BraidWord (n + 1)) :
    MonoidAlgebra.single u.toBraid (1 : ℤ[X]) ∈
      reflectionFiltration (permHom (n + 1) u.toBraid) ⊔
        heckeSkein (ℤ[X]) Polynomial.X (n + 1) := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [BraidWord.toBraid_nil, map_one]
    have h1 := single_ofPerm_mem_reflectionFiltration (1 : Equiv.Perm (Fin (n + 1)))
    rw [ofPerm_one] at h1; exact Submodule.mem_sup_left h1
  | append_singleton u x ih =>
    rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
      ← one_mul (1 : ℤ[X]), ← MonoidAlgebra.single_mul_single, map_mul]
    rcases Int.units_eq_one_or x.2 with hx | hx
    · rw [hx, Units.val_one, zpow_one, permHom_sigma]
      exact mul_single_sigma_mem_reflectionFiltration_sup_heckeSkein x.1 ih
    · have hinv : (transposition (n := n + 1) x.1)⁻¹ = transposition (n := n + 1) x.1 :=
        inv_eq_of_mul_eq_one_right (transposition_mul_self x.1)
      rw [hx, Units.val_neg, Units.val_one, zpow_neg_one, map_inv, permHom_sigma, hinv]
      exact mul_single_sigma_inv_mem_reflectionFiltration_sup_heckeSkein x.1 ih

/-- **Reflection-distance Hecke-skein expansion**: for every braid `b : BraidGroup (n + 1)`,
`single b 1` lies in `reflectionFiltration (permHom (n + 1) b)` modulo
`heckeSkein (ℤ[X]) Polynomial.X (n + 1)`. -/
theorem single_mem_reflectionFiltration_sup_heckeSkein (b : BraidGroup (n + 1)) :
    MonoidAlgebra.single b (1 : ℤ[X]) ∈
      reflectionFiltration (permHom (n + 1) b) ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1) := by
  obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective b
  exact single_toBraid_mem_reflectionFiltration_sup_heckeSkein u

end ReflectionFiltration

/-! ### 6. Word-length filtration on `(ℤ[X])[BraidGroup (n + 1)]` -/

section WordLengthFiltration

/-- The word-length `ℤ`-submodule filtration in `(ℤ[X])[BraidGroup (n + 1)]`, spanned over `ℤ` by
`single (ofPerm w) (X ^ p)` with `p + (permCoxeterSystem (n + 1)).length w ≤ L`. -/
def wordLengthFiltration (n L : ℕ) : Submodule ℤ (ℤ[X])[BraidGroup (n + 1)] :=
  Submodule.span ℤ {x : (ℤ[X])[BraidGroup (n + 1)] |
    ∃ (w : Equiv.Perm (Fin (n + 1))) (p : ℕ),
      p + (permCoxeterSystem (n + 1)).length w ≤ L ∧
        x = MonoidAlgebra.single (ofPerm w) (Polynomial.X ^ p)}

/-- Defining equation for `TauCeti.BraidGroup.wordLengthFiltration`. -/
theorem wordLengthFiltration_def (n L : ℕ) :
    wordLengthFiltration n L = Submodule.span ℤ {x : (ℤ[X])[BraidGroup (n + 1)] |
      ∃ (w : Equiv.Perm (Fin (n + 1))) (p : ℕ),
        p + (permCoxeterSystem (n + 1)).length w ≤ L ∧
          x = MonoidAlgebra.single (ofPerm w) (Polynomial.X ^ p)} := (rfl)

/-- Universal property of `wordLengthFiltration n L` as a `ℤ`-span. -/
theorem wordLengthFiltration_le_iff {n L : ℕ} {M : Submodule ℤ (ℤ[X])[BraidGroup (n + 1)]} :
    wordLengthFiltration n L ≤ M ↔
      ∀ (w : Equiv.Perm (Fin (n + 1))) (p : ℕ),
        p + (permCoxeterSystem (n + 1)).length w ≤ L →
          MonoidAlgebra.single (ofPerm w) (Polynomial.X ^ p) ∈ M := by
  rw [wordLengthFiltration_def, Submodule.span_le, Set.subset_def]
  exact ⟨fun h w p hle ↦ h _ ⟨w, p, hle, rfl⟩, by rintro h _ ⟨w, p, hle, rfl⟩; exact h w p hle⟩

/-- Every generator `single (ofPerm w) (X ^ p)` with `p + length w ≤ L` belongs to
`wordLengthFiltration n L`. -/
theorem single_ofPerm_X_pow_mem_wordLengthFiltration {n L : ℕ}
    {w : Equiv.Perm (Fin (n + 1))} {p : ℕ}
    (h : p + (permCoxeterSystem (n + 1)).length w ≤ L) :
    MonoidAlgebra.single (ofPerm w) (Polynomial.X ^ p) ∈ wordLengthFiltration n L :=
  Submodule.subset_span ⟨w, p, h, rfl⟩

/-- Every `single (ofPerm w) 1` with `length w ≤ L` belongs to `wordLengthFiltration n L`. -/
theorem single_ofPerm_one_mem_wordLengthFiltration {n L : ℕ}
    {w : Equiv.Perm (Fin (n + 1))} (h : (permCoxeterSystem (n + 1)).length w ≤ L) :
    MonoidAlgebra.single (ofPerm w) (1 : ℤ[X]) ∈ wordLengthFiltration n L := by
  have hmem := single_ofPerm_X_pow_mem_wordLengthFiltration (L := L) (w := w) (p := 0) (by omega)
  rwa [pow_zero] at hmem

/-- The identity `1 = single 1 1` belongs to `wordLengthFiltration n L` for every `L`. -/
theorem one_mem_wordLengthFiltration (n L : ℕ) :
    (1 : (ℤ[X])[BraidGroup (n + 1)]) ∈ wordLengthFiltration n L := by
  rw [MonoidAlgebra.one_def, ← ofPerm_one]
  exact single_ofPerm_one_mem_wordLengthFiltration (by simp)

/-- Monotonicity of `wordLengthFiltration n L` in the filtration level `L`. -/
theorem wordLengthFiltration_mono {n L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    wordLengthFiltration n L₁ ≤ wordLengthFiltration n L₂ :=
  wordLengthFiltration_le_iff.mpr fun _ _ hle ↦
    single_ofPerm_X_pow_mem_wordLengthFiltration (hle.trans h)

private theorem single_ofPerm_mul_sigma_X_pow_eq {n : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) (p : ℕ) :
    MonoidAlgebra.single (ofPerm w * sigma (n := n + 1) i) ((Polynomial.X : ℤ[X]) ^ p) =
      MonoidAlgebra.single (ofPerm w * (sigma (n := n + 1) i)⁻¹) ((Polynomial.X : ℤ[X]) ^ p) +
        MonoidAlgebra.single (ofPerm w) ((Polynomial.X : ℤ[X]) ^ (p + 1)) +
        ((Polynomial.X : ℤ[X]) ^ p) • heckeRelator (ℤ[X]) Polynomial.X (ofPerm w) 1 i := by
  rw [heckeRelator_def, mul_one, mul_one, mul_one, smul_sub, smul_sub, MonoidAlgebra.smul_single,
    MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, smul_eq_mul,
    ← pow_succ]; abel

private theorem single_ofPerm_mul_sigma_inv_X_pow_eq {n : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) (p : ℕ) :
    MonoidAlgebra.single (ofPerm w * (sigma (n := n + 1) i)⁻¹) ((Polynomial.X : ℤ[X]) ^ p) =
      MonoidAlgebra.single (ofPerm w * sigma (n := n + 1) i) ((Polynomial.X : ℤ[X]) ^ p) -
        MonoidAlgebra.single (ofPerm w) ((Polynomial.X : ℤ[X]) ^ (p + 1)) -
        ((Polynomial.X : ℤ[X]) ^ p) • heckeRelator (ℤ[X]) Polynomial.X (ofPerm w) 1 i := by
  rw [single_ofPerm_mul_sigma_X_pow_eq]; abel

private theorem mul_single_mem_wordLengthFiltration_sup_heckeSkein {n L : ℕ}
    {b : BraidGroup (n + 1)}
    (hb : ∀ (w : Equiv.Perm (Fin (n + 1))) (p : ℕ),
      p + (permCoxeterSystem (n + 1)).length w ≤ L →
        MonoidAlgebra.single (ofPerm w * b) (Polynomial.X ^ p) ∈
          wordLengthFiltration n (L + 1) ⊔
            (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ)
    {x : (ℤ[X])[BraidGroup (n + 1)]} (hx : x ∈ wordLengthFiltration n L) :
    x * MonoidAlgebra.single b (1 : ℤ[X]) ∈
      wordLengthFiltration n (L + 1) ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  refine (wordLengthFiltration_le_iff (M := (wordLengthFiltration n (L + 1) ⊔
    (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ).comap
      (LinearMap.mulRight ℤ (MonoidAlgebra.single b (1 : ℤ[X])))).mpr fun w p hle ↦ ?_) hx
  rw [Submodule.mem_comap, LinearMap.mulRight_apply, MonoidAlgebra.single_mul_single, mul_one]
  exact hb w p hle

/-- Right multiplication of `wordLengthFiltration n L` by `single (sigma i) 1` lands in
`wordLengthFiltration n (L + 1) ⊔ (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ`. -/
theorem mul_single_sigma_mem_wordLengthFiltration_sup_heckeSkein {n L : ℕ} (i : Fin n)
    {x : (ℤ[X])[BraidGroup (n + 1)]} (hx : x ∈ wordLengthFiltration n L) :
    x * MonoidAlgebra.single (sigma (n := n + 1) i) (1 : ℤ[X]) ∈
      wordLengthFiltration n (L + 1) ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  refine mul_single_mem_wordLengthFiltration_sup_heckeSkein (fun w p hle ↦ ?_) hx
  by_cases hdesc : (permCoxeterSystem (n + 1)).IsRightDescent w i
  · have hlen := (permCoxeterSystem (n + 1)).isRightDescent_iff.mp hdesc
    rw [permCoxeterSystem_simple] at hlen
    rw [single_ofPerm_mul_sigma_X_pow_eq, ofPerm_mul_sigma_inv_of_isRightDescent hdesc]
    exact add_mem
      (add_mem (Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega)))
        (Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega))))
      (Submodule.mem_sup_right (Submodule.smul_mem (heckeSkein (ℤ[X]) Polynomial.X (n + 1)) _
        (heckeRelator_mem_heckeSkein (ℤ[X]) Polynomial.X _ _ _)))
  · have hlen := (permCoxeterSystem (n + 1)).not_isRightDescent_iff.mp hdesc
    rw [permCoxeterSystem_simple] at hlen
    rw [ofPerm_mul_sigma_of_not_isRightDescent hdesc]
    exact Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega))

/-- Right multiplication of `wordLengthFiltration n L` by `single (sigma i)⁻¹ 1` lands in
`wordLengthFiltration n (L + 1) ⊔ (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ`. -/
theorem mul_single_sigma_inv_mem_wordLengthFiltration_sup_heckeSkein {n L : ℕ} (i : Fin n)
    {x : (ℤ[X])[BraidGroup (n + 1)]} (hx : x ∈ wordLengthFiltration n L) :
    x * MonoidAlgebra.single (sigma (n := n + 1) i)⁻¹ (1 : ℤ[X]) ∈
      wordLengthFiltration n (L + 1) ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  refine mul_single_mem_wordLengthFiltration_sup_heckeSkein (fun w p hle ↦ ?_) hx
  by_cases hdesc : (permCoxeterSystem (n + 1)).IsRightDescent w i
  · have hlen := (permCoxeterSystem (n + 1)).isRightDescent_iff.mp hdesc
    rw [permCoxeterSystem_simple] at hlen
    rw [ofPerm_mul_sigma_inv_of_isRightDescent hdesc]
    exact Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega))
  · have hlen := (permCoxeterSystem (n + 1)).not_isRightDescent_iff.mp hdesc
    rw [permCoxeterSystem_simple] at hlen
    rw [single_ofPerm_mul_sigma_inv_X_pow_eq, ofPerm_mul_sigma_of_not_isRightDescent hdesc]
    exact sub_mem
      (sub_mem (Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega)))
        (Submodule.mem_sup_left (single_ofPerm_X_pow_mem_wordLengthFiltration (by omega))))
      (Submodule.mem_sup_right (Submodule.smul_mem (heckeSkein (ℤ[X]) Polynomial.X (n + 1)) _
        (heckeRelator_mem_heckeSkein (ℤ[X]) Polynomial.X _ _ _)))

/-- Right multiplication by a signed elementary crossing `single (sigma i ^ ε) 1` maps
`wordLengthFiltration n L ⊔ (heckeSkein ...).restrictScalars ℤ` into level `L + 1`. -/
theorem mul_single_sigma_zpow_mem_wordLengthFiltration_sup_heckeSkein {n L : ℕ}
    (i : Fin n) (ε : ℤˣ) {x : (ℤ[X])[BraidGroup (n + 1)]}
    (hx : x ∈ wordLengthFiltration n L ⊔
      (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ) :
    x * MonoidAlgebra.single (sigma (n := n + 1) i ^ (ε : ℤ)) (1 : ℤ[X]) ∈
      wordLengthFiltration n (L + 1) ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_mul]
  refine add_mem ?_ (Submodule.mem_sup_right (mem_heckeSkein_mul (ℤ[X]) Polynomial.X hr _))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one]
    exact mul_single_sigma_mem_wordLengthFiltration_sup_heckeSkein i hm
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]
    exact mul_single_sigma_inv_mem_wordLengthFiltration_sup_heckeSkein i hm

end WordLengthFiltration

end BraidGroup

namespace BraidWord

open BraidGroup

/-- **Word-length Hecke-skein bound**: for every braid word `w : BraidWord (n + 1)`,
`single w.toBraid 1` belongs to `wordLengthFiltration n w.length` modulo
`(heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ`. -/
theorem single_toBraid_mem_wordLengthFiltration_sup_heckeSkein {n : ℕ} (w : BraidWord (n + 1)) :
    MonoidAlgebra.single w.toBraid (1 : ℤ[X]) ∈
      wordLengthFiltration n w.length ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [toBraid_nil, List.length_nil, ← MonoidAlgebra.one_def]
    exact Submodule.mem_sup_left (one_mem_wordLengthFiltration n 0)
  | append_singleton u x ih =>
    rw [toBraid_append, toBraid_cons, toBraid_nil, mul_one, List.length_append,
      List.length_singleton, ← one_mul (1 : ℤ[X]), ← MonoidAlgebra.single_mul_single]
    exact mul_single_sigma_zpow_mem_wordLengthFiltration_sup_heckeSkein x.1 x.2 ih

end BraidWord

namespace BraidGroup

/-- For any permutations `v, u : Equiv.Perm (Fin (n + 1))`, the product
`single (ofPerm v * ofPerm u) 1` lies in `wordLengthFiltration n (length v + length u)` modulo
`(heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ`. -/
theorem single_ofPerm_mul_ofPerm_mem_wordLengthFiltration_sup_heckeSkein {n : ℕ}
    (v u : Equiv.Perm (Fin (n + 1))) :
    MonoidAlgebra.single (ofPerm v * ofPerm u) (1 : ℤ[X]) ∈
      wordLengthFiltration n
          ((permCoxeterSystem (n + 1)).length v + (permCoxeterSystem (n + 1)).length u) ⊔
        (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ := by
  obtain ⟨wv, -, hlenv, hbraidv⟩ := exists_positive_braidWord_ofPerm v
  obtain ⟨wu, -, hlenu, hbraidu⟩ := exists_positive_braidWord_ofPerm u
  have hmem := BraidWord.single_toBraid_mem_wordLengthFiltration_sup_heckeSkein (wv ++ wu)
  rwa [BraidWord.toBraid_append, hbraidv, hbraidu, List.length_append, hlenv, hlenu] at hmem

end BraidGroup

end TauCeti
