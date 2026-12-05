module

public import PaperLib.RepresentationTheory.PadicGL.Defs
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Topology.Algebra.Group.Units

/-!
# Klingen Unipotent Characters and Rank-4 Clifford Models

Under standard Lean axioms, algebraic and topological infrastructure for Klingen degenerate
unipotent characters
$\psi_{\boldsymbol{\epsilon}}$ on $N_{2n}(R)$, explicit rank-4 Klingen subgroups ($S \simeq
\mathrm{SL}_2$, $U = U_{1,2,1}$, $U' = U \cap P(\mathrm{Sp}_4)$, $N \le S$), torus normalizers, the
smooth Clifford induction model $\mathrm{c\text{-}Ind}_N^S(\sigma_{U,\xi})$, and unconditional
base-case and separation witnesses.

## Main declarations

* Klingen characters: `PadicGL.klingenSuperdiagSum`, `PadicGL.klingenUnipotentChar`,
  `PadicGL.twoBlockUnipotent_reindex_mem_maxUnipotent`,
  `PadicGL.klingenUnipotentChar_eq_one_on_twoBlockUnipotent`.
* Rank-4 Klingen subgroups, $\xi$, torus elements & Clifford model: `PadicGL.gl4MiddleSL2Hom`,
  `PadicGL.gl4MiddleSL2`, `PadicGL.gl4U121`, `PadicGL.gl4U121Unit`, `PadicGL.gl4U121CapMirabolic`,
  `PadicGL.gl4MiddleUnipotent`, `PadicGL.symplecticMirabolic_two_eq_mul`,
  `PadicGL.maxUnipotent_four_eq_mul`, `PadicGL.gl4XiChar`, `PadicGL.gl4TorusA`, `PadicGL.gl4TorusS`,
  `PadicGL.gl4TorusD`, `PadicGL.gl4SubgroupNInS`, `PadicGL.gl4UPrimeCoinvRep`,
  `PadicGL.gl4UCoinvRep`, `PadicGL.gl4UPrimeToU`, `PadicGL.gl4CliffordInd`,
  `PadicGL.gl4CliffordTorusA`.
* Base cases & witnesses: `PadicGL.dijolsPrasad_klingen_base_one`,
  `PadicGL.gl4U121CapMirabolic_nontrivial_witness`, `PadicGL.klingenUnipotentChar_nontrivial_two`.
-/

@[expose] public section

open Matrix Finset
open scoped Pointwise

namespace PadicGL

open PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 1: Klingen degenerate unipotent character $\psi_{\boldsymbol{\epsilon}}$ -/

section KlingenChar

/-- Klingen degenerate superdiagonal sum
$\sum_{k=0}^{n-2} \epsilon_k (u_{k, k+1} + u_{2n-k-2, 2n-k-1})$ on $2n \times 2n$ matrices. -/
def klingenSuperdiagSum {R : Type*} [AddCommMonoid R] (n : ℕ) (ε : Fin (n - 1) → Bool)
    (u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  ∑ k : Fin (n - 1), if ε k then
    u ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ +
    u ⟨2 * n - k.1 - 2, by omega⟩ ⟨2 * n - k.1 - 1, by omega⟩ else 0

lemma klingenSuperdiagSum_def {R : Type*} [AddCommMonoid R] (n : ℕ) (ε : Fin (n - 1) → Bool)
    (u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    klingenSuperdiagSum n ε u = ∑ k : Fin (n - 1), if ε k then
      u ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ +
      u ⟨2 * n - k.1 - 2, by omega⟩ ⟨2 * n - k.1 - 1, by omega⟩ else 0 := rfl

@[simp, grind =] lemma klingenSuperdiagSum_zero {R : Type*} [AddCommMonoid R] (n : ℕ)
    (ε : Fin (n - 1) → Bool) :
    klingenSuperdiagSum n ε (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = 0 := by
  simp [klingenSuperdiagSum]

/-- The Klingen superdiagonal sum vanishes on the identity matrix. -/
@[simp, grind =] theorem klingenSuperdiagSum_one (R : Type*) [Semiring R] (n : ℕ)
    (ε : Fin (n - 1) → Bool) :
    klingenSuperdiagSum n ε (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = 0 := by
  rw [klingenSuperdiagSum_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs
  · simp [Fin.ext_iff, show 2 * n - k.1 - 2 ≠ 2 * n - k.1 - 1 by omega]
  · rfl

private lemma maxUnipotent_mul_superdiag {R : Type*} [CommRing R] {r : ℕ}
    (u v : AutomorphicForm.maxUnipotentSubgroup R r) (i j : Fin r) (hji : j.1 = i.1 + 1) :
    (u * v).1.val i j = u.1.val i j + v.1.val i j := by
  rcases u.2 with ⟨hu_d, hu_l, -, -⟩; rcases v.2 with ⟨hv_d, hv_l, -, -⟩
  change (u.1.val * v.1.val) i j = u.1.val i j + v.1.val i j; rw [Matrix.mul_apply]
  have hsub : ∑ k, u.1.val i k * v.1.val k j =
      ∑ k ∈ ({i, j} : Finset (Fin r)), u.1.val i k * v.1.val k j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hik : k < i
    · rw [hu_l i k hik, zero_mul]
    · have : j < k := Fin.lt_def.mpr (by
        have := not_lt.mp hik; have := mt Fin.ext hk.1; have := mt Fin.ext hk.2; omega)
      rw [hv_l k j this, mul_zero]
  rw [hsub, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; omega),
    hu_d i i rfl, hv_d j j rfl, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one,
    add_comm]

/-- On $N_{2n}(R)$, `klingenSuperdiagSum` converts matrix multiplication into addition. -/
theorem klingenSuperdiagSum_mul {R : Type*} [CommRing R] (n : ℕ) (ε : Fin (n - 1) → Bool)
    (u v : AutomorphicForm.maxUnipotentSubgroup R (2 * n)) :
    klingenSuperdiagSum n ε (u * v).1.val =
      klingenSuperdiagSum n ε u.1.val + klingenSuperdiagSum n ε v.1.val := by
  rw [klingenSuperdiagSum_def, klingenSuperdiagSum_def, klingenSuperdiagSum_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · rw [maxUnipotent_mul_superdiag u v ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ rfl,
      maxUnipotent_mul_superdiag u v ⟨2 * n - k.1 - 2, by omega⟩ ⟨2 * n - k.1 - 1, by omega⟩
        (by dsimp; omega)]
    abel
  · simp

/-- The Klingen degenerate unipotent character
$\psi_{\boldsymbol{\epsilon}}(u) = \psi\bigl(\sum_{j=1}^{n-1} \epsilon_j
(u_{j,j+1} + u_{2n-j, 2n-j+1})\bigr)$ on $N_{2n}(R)$. -/
def klingenUnipotentChar {R : Type*} [CommRing R] (n : ℕ) (ψ : AddChar R ℂ)
    (ε : Fin (n - 1) → Bool) : AutomorphicForm.maxUnipotentSubgroup R (2 * n) →* ℂ where
  toFun u := ψ (klingenSuperdiagSum n ε u.1.val)
  map_one' := by
    change ψ (klingenSuperdiagSum n ε (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R)) = 1
    rw [klingenSuperdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    change ψ (klingenSuperdiagSum n ε (u * v).1.val) =
      ψ (klingenSuperdiagSum n ε u.1.val) * ψ (klingenSuperdiagSum n ε v.1.val)
    rw [klingenSuperdiagSum_mul, AddChar.map_add_eq_mul]

lemma klingenUnipotentChar_def {R : Type*} [CommRing R] (n : ℕ) (ψ : AddChar R ℂ)
    (ε : Fin (n - 1) → Bool) (u : AutomorphicForm.maxUnipotentSubgroup R (2 * n)) :
    klingenUnipotentChar n ψ ε u = ψ (klingenSuperdiagSum n ε u.1.val) := rfl

@[simp, grind =] lemma klingenUnipotentChar_apply {R : Type*} [CommRing R] (n : ℕ)
    (ψ : AddChar R ℂ) (ε : Fin (n - 1) → Bool)
    (u : AutomorphicForm.maxUnipotentSubgroup R (2 * n)) :
    klingenUnipotentChar n ψ ε u = ψ (klingenSuperdiagSum n ε u.1.val) := rfl

/-- For $n = 1$, every Klingen degenerate unipotent character on $N_2(R)$ is trivial. -/
@[simp, grind =] theorem klingenUnipotentChar_one {R : Type*} [CommRing R] (ψ : AddChar R ℂ)
    (ε : Fin (1 - 1) → Bool) : klingenUnipotentChar 1 ψ ε = 1 := by
  ext u; rw [klingenUnipotentChar_apply, MonoidHom.one_apply,
    show klingenSuperdiagSum 1 ε u.1.val = 0 from Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k,
    AddChar.map_zero_eq_one]

/-- When every selector bit is `false`, `klingenUnipotentChar` is the trivial character `1`. -/
@[simp, grind =] theorem klingenUnipotentChar_false {R : Type*} [CommRing R] (n : ℕ)
    (ψ : AddChar R ℂ) : klingenUnipotentChar n ψ (fun _ ↦ false) = 1 := by
  ext u; simp [klingenUnipotentChar_apply, klingenSuperdiagSum_def, AddChar.map_zero_eq_one]

private lemma twoBlockUnipotent_block_entry {R : Type*} [CommRing R] {n : ℕ}
    {v : GL (Fin (n + n)) R} (hv : v ∈ twoBlockUnipotent R n n) :
    (∀ i j : Fin n, v.val (Fin.castAdd n i) (Fin.castAdd n j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin n, v.val (Fin.natAdd n i) (Fin.natAdd n j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin (n + n), n ≤ i.1 → j.1 < n → v.val i j = 0) := by
  rcases (mem_twoBlockUnipotent_iff R).mp hv with ⟨hpar, hker⟩
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, (mem_twoBlockParabolic_iff.mp hpar).1⟩
  · simpa [twoBlockLeviProj_fst_apply, Matrix.one_apply] using
      congrArg (fun g : GL (Fin n) R ↦ g.val i j) (congrArg Prod.fst hker)
  · simpa [twoBlockLeviProj_snd_apply, Matrix.one_apply] using
      congrArg (fun g : GL (Fin n) R ↦ g.val i j) (congrArg Prod.snd hker)

/-- Every element of $U_{n,n}(R)$ embeds into $N_{2n}(R)$ via `finCongr (two_mul n).symm`. -/
theorem twoBlockUnipotent_reindex_mem_maxUnipotent {R : Type*} [CommRing R] (n : ℕ)
    {u : GL (Fin (n + n)) R} (hu : u ∈ twoBlockUnipotent R n n) :
    Equiv.reindexGL (finCongr (two_mul n).symm) R u ∈
      AutomorphicForm.maxUnipotentSubgroup R (2 * n) := by
  have hcast {i : Fin (2 * n)} (hi : i.1 < n) :
      Fin.castAdd n (⟨i.1, hi⟩ : Fin n) = finCongr (two_mul n) i := Fin.ext rfl
  have hnat {i : Fin (2 * n)} (hi : ¬ i.1 < n) :
      Fin.natAdd n (⟨i.1 - n, by omega⟩ : Fin n) = finCongr (two_mul n) i :=
    Fin.ext (by simp; omega)
  have hhalf {v : GL (Fin (n + n)) R} (hv : v ∈ twoBlockUnipotent R n n) :
      (∀ i j : Fin (2 * n), i = j → (Equiv.reindexGL (finCongr (two_mul n).symm) R v).val i j =
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) i j) ∧
      (∀ i j : Fin (2 * n), j < i →
        (Equiv.reindexGL (finCongr (two_mul n).symm) R v).val i j = 0) := by
    rcases twoBlockUnipotent_block_entry hv with ⟨h1, h2, hlo⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · subst hij; rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, Matrix.one_apply_eq]
      by_cases hi : i.1 < n
      · simpa [hcast hi] using h1 ⟨i.1, hi⟩ ⟨i.1, hi⟩
      · have hm := h2 ⟨i.1 - n, by omega⟩ ⟨i.1 - n, by omega⟩; rw [hnat hi] at hm; simpa using hm
    · rw [Equiv.coe_reindexGL, Matrix.submatrix_apply]; have hij' : j.1 < i.1 := hij
      by_cases hi : i.1 < n
      · simpa [hcast hi, hcast (show j.1 < n by omega), Fin.ext_iff, show i.1 ≠ j.1 by omega]
          using h1 ⟨i.1, hi⟩ ⟨j.1, by omega⟩
      · by_cases hj : j.1 < n
        · exact hlo (finCongr (two_mul n) i) (finCongr (two_mul n) j)
            (by simp; omega) (by simp; omega)
        · have hm := h2 ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩
          rw [hnat hi, hnat hj] at hm
          simpa [Fin.ext_iff, show i.1 - n ≠ j.1 - n by omega] using hm
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  have h1 := hhalf hu; have h2 := hhalf (Subgroup.inv_mem _ hu)
  exact ⟨h1.1, h1.2,
    fun i j hij ↦ by simpa [← map_inv] using h2.1 i j hij,
    fun i j hij ↦ by simpa [← map_inv] using h2.2 i j hij⟩

/-- Every Klingen degenerate unipotent character $\psi_{\boldsymbol{\epsilon}}$ is trivial on
$U_{n,n}(R)$. -/
theorem klingenUnipotentChar_eq_one_on_twoBlockUnipotent {R : Type*} [CommRing R] (n : ℕ)
    (ψ : AddChar R ℂ) (ε : Fin (n - 1) → Bool)
    (u : AutomorphicForm.maxUnipotentSubgroup R (2 * n))
    (hu : Equiv.reindexGL (finCongr (two_mul n)) R u.1 ∈ twoBlockUnipotent R n n) :
    klingenUnipotentChar n ψ ε u = 1 := by
  rcases twoBlockUnipotent_block_entry hu with ⟨h1, h2, -⟩
  rw [klingenUnipotentChar_apply]
  suffices klingenSuperdiagSum n ε u.1.val = 0 by rw [this, AddChar.map_zero_eq_one]
  rw [klingenSuperdiagSum_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs
  · have ha : u.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = 0 := by
      have hm := h1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      rw [Equiv.coe_reindexGL, Matrix.submatrix_apply] at hm; simpa [Fin.ext_iff] using hm
    have hb : u.1.val ⟨2 * n - k.1 - 2, by omega⟩ ⟨2 * n - k.1 - 1, by omega⟩ = 0 := by
      have hm := h2 ⟨n - k.1 - 2, by omega⟩ ⟨n - k.1 - 1, by omega⟩
      rw [Equiv.coe_reindexGL, Matrix.submatrix_apply,
        show (finCongr (two_mul n)).symm (Fin.natAdd n ⟨n - k.1 - 2, by omega⟩) =
          ⟨2 * n - k.1 - 2, by omega⟩ by ext; simp; omega,
        show (finCongr (two_mul n)).symm (Fin.natAdd n ⟨n - k.1 - 1, by omega⟩) =
          ⟨2 * n - k.1 - 1, by omega⟩ by ext; simp; omega] at hm
      simpa [Fin.ext_iff, show n - k.1 - 2 ≠ n - k.1 - 1 by omega] using hm
    rw [ha, hb, add_zero]
  · rfl
end KlingenChar

/-! ### Section 2: Rank-4 Klingen subgroups, character $\xi$, torus elements, and Clifford model -/

private lemma sl2_det_eq_one {R : Type*} [CommRing R] (s : Matrix.SpecialLinearGroup (Fin 2) R) :
    s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact s.2

private lemma diagUnit_inv {R : Type*} [CommRing R] {r : ℕ} (d : Fin r → Rˣ) :
    (diagUnit d)⁻¹ = diagUnit fun i ↦ (d i)⁻¹ :=
  (eq_inv_of_mul_eq_one_left (Units.ext <| by
    rw [Units.val_mul, diagUnit_def, diagUnit_def, Matrix.diagonal_mul_diagonal]; simp)).symm

private lemma diagUnit_val_apply {R : Type*} [CommRing R] {r : ℕ} (d : Fin r → Rˣ) (i j : Fin r) :
    (diagUnit d).val i j = if i = j then (d i : R) else 0 := by
  rw [diagUnit_def, Matrix.diagonal_apply]

private lemma diagUnit_mul_apply {R : Type*} [CommRing R] {r : ℕ} (d : Fin r → Rˣ)
    (u : GL (Fin r) R) (i j : Fin r) : (diagUnit d * u).val i j = (d i : R) * u.val i j := by
  rw [Units.val_mul, diagUnit_def, Matrix.diagonal_mul]

private lemma mul_diagUnit_apply {R : Type*} [CommRing R] {r : ℕ} (u : GL (Fin r) R)
    (d : Fin r → Rˣ) (i j : Fin r) : (u * diagUnit d).val i j = u.val i j * (d j : R) := by
  rw [Units.val_mul, diagUnit_def, Matrix.mul_diagonal]

private lemma diagUnit_conj_apply {R : Type*} [CommRing R] {r : ℕ} (d : Fin r → Rˣ)
    (u : GL (Fin r) R) (i j : Fin r) :
    (diagUnit d * u * (diagUnit d)⁻¹).val i j = (d i : R) * u.val i j * (((d j)⁻¹ : Rˣ) : R) := by
  rw [diagUnit_inv, mul_diagUnit_apply, diagUnit_mul_apply]

private lemma fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

section Rank4Ring
variable (R : Type*) [CommRing R]

/-- Embedding $\mathrm{SL}_2(R) \to \mathrm{GL}_4(R)$ sending $s \mapsto \mathrm{diag}(1, s, 1)$. -/
def gl4MiddleSL2Hom : Matrix.SpecialLinearGroup (Fin 2) R →* GL (Fin 4) R where
  toFun s :=
    { val := Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => s.1 0 0 | 1, 2 => s.1 0 1
        | 2, 1 => s.1 1 0 | 2, 2 => s.1 1 1 | _, _ => 0
      inv := Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => s.1 1 1 | 1, 2 => -s.1 0 1
        | 2, 1 => -s.1 1 0 | 2, 2 => s.1 0 0 | _, _ => 0
      val_inv := Matrix.ext fun i j ↦ by
        have hd := sl2_det_eq_one s; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
          first | linear_combination | linear_combination hd
      inv_val := Matrix.ext fun i j ↦ by
        have hd := sl2_det_eq_one s; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
          first | linear_combination | linear_combination hd }
  map_one' := Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  map_mul' _ _ := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

@[simp, grind =] lemma gl4MiddleSL2Hom_val (s : Matrix.SpecialLinearGroup (Fin 2) R)
    (i j : Fin 4) : (gl4MiddleSL2Hom R s).val i j = match i.1, j.1 with
      | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => s.1 0 0 | 1, 2 => s.1 0 1
      | 2, 1 => s.1 1 0 | 2, 2 => s.1 1 1 | _, _ => 0 := rfl

private lemma gl4MiddleSL2Hom_inv (s : Matrix.SpecialLinearGroup (Fin 2) R) (i j : Fin 4) :
    (gl4MiddleSL2Hom R s).inv i j = match i.1, j.1 with
      | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => s.1 1 1 | 1, 2 => -s.1 0 1
      | 2, 1 => -s.1 1 0 | 2, 2 => s.1 0 0 | _, _ => 0 := rfl

/-- The middle symplectic subgroup $S = \{\mathrm{diag}(1, s, 1) : s \in \mathrm{SL}_2(R)\}$. -/
def gl4MiddleSL2 : Subgroup (GL (Fin 4) R) := (gl4MiddleSL2Hom R).range

lemma gl4MiddleSL2_def : gl4MiddleSL2 R = (gl4MiddleSL2Hom R).range := rfl

@[simp, grind =] lemma mem_gl4MiddleSL2_iff {g : GL (Fin 4) R} :
    g ∈ gl4MiddleSL2 R ↔ ∃ s : Matrix.SpecialLinearGroup (Fin 2) R, gl4MiddleSL2Hom R s = g :=
  Iff.rfl

/-- The unipotent radical $U = U_{1,2,1}(R) \le \mathrm{GL}_4(R)$. -/
def gl4U121 : Subgroup (GL (Fin 4) R) := threeBlockUnipotent R 1 2 1

lemma gl4U121_def : gl4U121 R = threeBlockUnipotent R 1 2 1 := rfl

variable {R} in
/-- Explicit matrix constructor $u(x_1, x_2, y_1, y_2, z) \in U_{1,2,1}(R)$. -/
def gl4U121Unit (x₁ x₂ y₁ y₂ z : R) : GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => x₁ | 0, 2 => x₂ | 0, 3 => z
    | 1, 1 => 1 | 1, 3 => y₁ | 2, 2 => 1 | 2, 3 => y₂ | 3, 3 => 1 | _, _ => 0
  inv := Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => -x₁ | 0, 2 => -x₂ | 0, 3 => x₁ * y₁ + x₂ * y₂ - z
    | 1, 1 => 1 | 1, 3 => -y₁ | 2, 2 => 1 | 2, 3 => -y₂ | 3, 3 => 1 | _, _ => 0
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;> ring
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;> ring

variable {R} in
@[simp, grind =] lemma gl4U121Unit_val (x₁ x₂ y₁ y₂ z : R) (i j : Fin 4) :
    (gl4U121Unit x₁ x₂ y₁ y₂ z).val i j = match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => x₁ | 0, 2 => x₂ | 0, 3 => z
      | 1, 1 => 1 | 1, 3 => y₁ | 2, 2 => 1 | 2, 3 => y₂ | 3, 3 => 1 | _, _ => 0 := rfl

variable {R} in
/-- Entrywise characterization of membership in $U_{1,2,1}(R)$. -/
theorem mem_gl4U121_iff_eq_unit {u : GL (Fin 4) R} :
    u ∈ gl4U121 R ↔ ∃ x₁ x₂ y₁ y₂ z : R, u = gl4U121Unit x₁ x₂ y₁ y₂ z := by
  constructor
  · intro hu; rcases (mem_threeBlockUnipotent_iff R).mp hu with ⟨hpar, hker⟩
    have hpar' := (mem_threeBlockParabolic_iff R).mp hpar
    have hdef := threeBlockLeviProj_def R (a := 1) (b := 2) (c := 1) ⟨u, hpar⟩
    have h1 := congrFun (congrFun (congrArg (fun p ↦ p.1.val) hker) 0) 0
    have h3 := congrFun (congrFun (congrArg (fun p ↦ p.2.2.val) hker) 0) 0
    rw [hdef.1, Matrix.submatrix_apply] at h1; rw [hdef.2.2, Matrix.submatrix_apply] at h3
    have hb2 (i j : Fin 2) : u.val ⟨1 + i.1, by omega⟩ ⟨1 + j.1, by omega⟩ =
        if i = j then 1 else 0 := by
      have h := congrFun (congrFun (congrArg (fun p ↦ p.2.1.val) hker) i) j
      rw [hdef.2.1, Matrix.submatrix_apply] at h
      exact (by simpa [Matrix.one_apply] using h :
        u.val (threeBlockIdx2 1 2 1 i) (threeBlockIdx2 1 2 1 j) = if i = j then 1 else 0)
    have hu00 : u.val 0 0 = 1 :=
      (by simpa using h1 : u.val (threeBlockIdx1 1 2 1 0) (threeBlockIdx1 1 2 1 0) = 1)
    have hu33 : u.val 3 3 = 1 :=
      (by simpa using h3 : u.val (threeBlockIdx3 1 2 1 0) (threeBlockIdx3 1 2 1 0) = 1)
    refine ⟨u.val 0 1, u.val 0 2, u.val 1 3, u.val 2 3, u.val 0 3, Units.ext <| Matrix.ext ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [gl4U121Unit_val, hu00, hu33, show u.val 1 1 = 1 by simpa using hb2 0 0,
        show u.val 1 2 = 0 by simpa using hb2 0 1, show u.val 2 1 = 0 by simpa using hb2 1 0,
        show u.val 2 2 = 1 by simpa using hb2 1 1, hpar'.1 1 0 (by decide),
        hpar'.1 2 0 (by decide), hpar'.1 3 0 (by decide), hpar'.1 3 1 (by decide),
        hpar'.1 3 2 (by decide)]
  · rintro ⟨x₁, x₂, y₁, y₂, z, rfl⟩
    rw [gl4U121_def, mem_threeBlockUnipotent_iff]
    refine ⟨(mem_threeBlockParabolic_iff R).mpr ⟨fun i j hlt ↦ ?_, fun i j hlt ↦ ?_⟩,
      Prod.ext (Units.ext <| Matrix.ext fun i j ↦ by
        rw [(threeBlockLeviProj_def R _).1, Matrix.submatrix_apply]; fin_cases i; fin_cases j; rfl)
        (Prod.ext (Units.ext <| Matrix.ext fun i j ↦ by
          rw [(threeBlockLeviProj_def R _).2.1, Matrix.submatrix_apply]
          fin_cases i <;> fin_cases j <;> rfl)
          (Units.ext <| Matrix.ext fun i j ↦ by
            rw [(threeBlockLeviProj_def R _).2.2, Matrix.submatrix_apply]
            fin_cases i; fin_cases j; rfl))⟩ <;>
      (rw [Fin.lt_def, threeBlockPartition_blockOf_val, threeBlockPartition_blockOf_val] at hlt
       fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl)

/-- The subgroup $U' = U_{1,2,1}(R) \cap P(\mathrm{Sp}_4(R)) \le \mathrm{GL}_4(R)$. -/
def gl4U121CapMirabolic : Subgroup (GL (Fin 4) R) := gl4U121 R ⊓ symplecticMirabolic R 2

lemma gl4U121CapMirabolic_def :
    gl4U121CapMirabolic R = gl4U121 R ⊓ symplecticMirabolic R 2 := rfl

variable {R} in
private lemma antiDiagJ_two_apply (i j : Fin (2 * 2)) : antiDiagJ R 2 i j =
    match i.1, j.1 with | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => -1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [antiDiagJ_apply]

private lemma sum_univ_two_mul_two {α : Type*} [AddCommMonoid α] (f : Fin (2 * 2) → α) :
    ∑ i : Fin (2 * 2), f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

variable {R} in
/-- $u(x_1, x_2, y_1, y_2, z) \in U'$ iff $y_1 = x_2$ and $y_2 = -x_1$. -/
theorem gl4U121Unit_mem_gl4U121CapMirabolic_iff (x₁ x₂ y₁ y₂ z : R) :
    gl4U121Unit x₁ x₂ y₁ y₂ z ∈ gl4U121CapMirabolic R ↔ y₁ = x₂ ∧ y₂ = -x₁ := by
  rw [gl4U121CapMirabolic_def, Subgroup.mem_inf, mem_symplecticMirabolic_iff,
    mem_antiDiagSymplectic_iff]
  constructor
  · rintro ⟨-, hsp, -⟩
    have h13 := congrFun (congrFun hsp 1) 3; have h23 := congrFun (congrFun hsp 2) 3
    simp only [Matrix.mul_apply, sum_univ_two_mul_two, Matrix.transpose_apply, antiDiagJ_two_apply,
      gl4U121Unit_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul] at h13 h23
    exact ⟨by linear_combination -h23, by linear_combination h13⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_gl4U121_iff_eq_unit.mpr ⟨_, _, _, _, _, rfl⟩, Matrix.ext fun i j ↦ ?_,
      fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [gl4U121Unit_val]⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, sum_univ_two_mul_two, Matrix.transpose_apply,
        antiDiagJ_two_apply, gl4U121Unit_val, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin4_val_three] <;> ring

variable {R} in
/-- Elementary middle unipotent matrix $I_4 + t E_{2,3} \in \mathrm{GL}_4(R)$. -/
def gl4MiddleUnipotentUnit (t : R) : GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else if i = 1 ∧ j = 2 then t else 0
  inv := Matrix.of fun i j : Fin 4 ↦ if i = j then 1 else if i = 1 ∧ j = 2 then -t else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

variable {R} in
@[simp, grind =] lemma gl4MiddleUnipotentUnit_val (t : R) (i j : Fin 4) :
    (gl4MiddleUnipotentUnit t).val i j =
      if i = j then 1 else if i = 1 ∧ j = 2 then t else 0 := rfl

/-- The middle unipotent subgroup $N = \{I_4 + t E_{2,3} : t \in R\} \le S$. -/
def gl4MiddleUnipotent : Subgroup (GL (Fin 4) R) where
  carrier := {g : GL (Fin 4) R | ∃ t : R, gl4MiddleUnipotentUnit t = g}
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩; exact ⟨t₁ + t₂, Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [gl4MiddleUnipotentUnit, Matrix.mul_apply, Fin.sum_univ_four, add_comm]⟩
  one_mem' := ⟨0, Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [gl4MiddleUnipotentUnit]⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩; exact ⟨-t, Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [gl4MiddleUnipotentUnit]⟩

lemma gl4MiddleUnipotent_def : (gl4MiddleUnipotent R : Set (GL (Fin 4) R)) =
    {g : GL (Fin 4) R | ∃ t : R, gl4MiddleUnipotentUnit t = g} := rfl

@[simp, grind =] lemma mem_gl4MiddleUnipotent_iff {g : GL (Fin 4) R} :
    g ∈ gl4MiddleUnipotent R ↔ ∃ t : R, gl4MiddleUnipotentUnit t = g := Iff.rfl

/-- Inclusion $N \le S$. -/
theorem gl4MiddleUnipotent_le_gl4MiddleSL2 : gl4MiddleUnipotent R ≤ gl4MiddleSL2 R := by
  rintro _ ⟨t, rfl⟩
  exact ⟨⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t else 0, by
      simp [Matrix.det_fin_two]⟩, Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [gl4MiddleSL2Hom, gl4MiddleUnipotentUnit]⟩

/-- Inclusion $S \le P(\mathrm{Sp}_4(R))$. -/
theorem gl4MiddleSL2_le_symplecticMirabolic : gl4MiddleSL2 R ≤ symplecticMirabolic R 2 := by
  rintro _ ⟨s, rfl⟩; have hd := sl2_det_eq_one s
  rw [mem_symplecticMirabolic_iff, mem_antiDiagSymplectic_iff]
  refine ⟨Matrix.ext fun i j ↦ ?_,
    fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [gl4MiddleSL2Hom_val]⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, sum_univ_two_mul_two, Matrix.transpose_apply, antiDiagJ_two_apply,
      gl4MiddleSL2Hom_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
    first | linear_combination | linear_combination hd | linear_combination -hd

/-- Inclusion $U' \le P(\mathrm{Sp}_4(R))$. -/
theorem gl4U121CapMirabolic_le_symplecticMirabolic :
    gl4U121CapMirabolic R ≤ symplecticMirabolic R 2 := inf_le_right

/-- $S$ normalizes $U = U_{1,2,1}(R)$. -/
theorem gl4MiddleSL2_normalizes_gl4U121 {s u : GL (Fin 4) R} (hs : s ∈ gl4MiddleSL2 R)
    (hu : u ∈ gl4U121 R) : s * u * s⁻¹ ∈ gl4U121 R := by
  rcases hs with ⟨M, rfl⟩; rcases mem_gl4U121_iff_eq_unit.mp hu with ⟨x₁, x₂, y₁, y₂, z, rfl⟩
  have hd := sl2_det_eq_one M; rw [mem_gl4U121_iff_eq_unit]
  refine ⟨x₁ * M.1 1 1 - x₂ * M.1 1 0, -x₁ * M.1 0 1 + x₂ * M.1 0 0,
    M.1 0 0 * y₁ + M.1 0 1 * y₂, M.1 1 0 * y₁ + M.1 1 1 * y₂, z,
    Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  change ((gl4MiddleSL2Hom R M).val * (gl4U121Unit x₁ x₂ y₁ y₂ z).val *
    (gl4MiddleSL2Hom R M).inv) i j = (gl4U121Unit _ _ _ _ _).val i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, gl4MiddleSL2Hom_val, gl4MiddleSL2Hom_inv,
      gl4U121Unit_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
    first | linear_combination | linear_combination hd

/-- $S$ normalizes $U' = U_{1,2,1}(R) \cap P(\mathrm{Sp}_4(R))$. -/
theorem gl4MiddleSL2_normalizes_gl4U121CapMirabolic {s u : GL (Fin 4) R}
    (hs : s ∈ gl4MiddleSL2 R) (hu : u ∈ gl4U121CapMirabolic R) :
    s * u * s⁻¹ ∈ gl4U121CapMirabolic R :=
  ⟨gl4MiddleSL2_normalizes_gl4U121 R hs hu.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (gl4MiddleSL2_le_symplecticMirabolic R hs) hu.2)
      (Subgroup.inv_mem _ (gl4MiddleSL2_le_symplecticMirabolic R hs))⟩

/-- $S \cap U' = \{1\}$. -/
theorem gl4MiddleSL2_disjoint_gl4U121CapMirabolic :
    Disjoint (gl4MiddleSL2 R) (gl4U121CapMirabolic R) := by
  rw [Subgroup.disjoint_def]; rintro g ⟨M, rfl⟩ hu
  rcases mem_gl4U121_iff_eq_unit.mp hu.1 with ⟨x₁, x₂, y₁, y₂, z, hEq⟩
  have hval (i j : Fin 4) := congrFun (congrFun (congrArg (fun x : GL (Fin 4) R ↦ x.val) hEq) i) j
  exact Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [gl4MiddleSL2Hom_val, show M.1 0 0 = 1 by simpa using hval 1 1,
        show M.1 0 1 = 0 by simpa using hval 1 2, show M.1 1 0 = 0 by simpa using hval 2 1,
        show M.1 1 1 = 1 by simpa using hval 2 2]

/-- Semidirect product factorization $P(\mathrm{Sp}_4(R)) = S \cdot U'$. -/
theorem symplecticMirabolic_two_eq_mul {h : GL (Fin 4) R} (hh : h ∈ symplecticMirabolic R 2) :
    ∃ s ∈ gl4MiddleSL2 R, ∃ u ∈ gl4U121CapMirabolic R, h = s * u := by
  rcases hh with ⟨hsp, hfix⟩
  have h0 (i : Fin 4) : h.val i 0 = if i = 0 then 1 else 0 := by
    simpa [Matrix.mulVec_single_one, Pi.single_apply] using congrFun (hfix (by omega)) i
  have hsp' : h.valᵀ * antiDiagJ R 2 * h.val = antiDiagJ R 2 := hsp
  have hrow3 (j : Fin 4) : h.val 3 j = if j = 3 then 1 else 0 := by
    have hsp0j := congrFun (congrFun hsp' 0) j
    simp [Matrix.mul_apply, Fin.sum_univ_four, h0] at hsp0j; fin_cases j <;> simpa using hsp0j
  let M : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
    h.val ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
  have hdetM : M.det = 1 := by
    have hsp12 := congrFun (congrFun hsp' 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow3] at hsp12
    rw [Matrix.det_fin_two]; dsimp [M]; linear_combination hsp12
  let s0 : Matrix.SpecialLinearGroup (Fin 2) R := ⟨M, hdetM⟩
  let s : GL (Fin 4) R := gl4MiddleSL2Hom R s0
  have hs : s ∈ gl4MiddleSL2 R := ⟨s0, rfl⟩
  let u : GL (Fin 4) R := s⁻¹ * h
  have huU : u ∈ gl4U121 R := by
    rw [mem_gl4U121_iff_eq_unit]
    refine ⟨u.val 0 1, u.val 0 2, u.val 1 3, u.val 2 3, u.val 0 3, Units.ext <| Matrix.ext ?_⟩
    have hd : h.val 1 1 * h.val 2 2 - h.val 1 2 * h.val 2 1 = 1 := by
      simpa [Matrix.det_fin_two, M] using hdetM
    have hsinv (i j : Fin 4) : s.inv i j = match i.1, j.1 with
        | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => h.val 2 2 | 1, 2 => -h.val 1 2
        | 2, 1 => -h.val 2 1 | 2, 2 => h.val 1 1 | _, _ => 0 := by
      rw [show s.inv i j = (gl4MiddleSL2Hom R s0).inv i j from rfl, gl4MiddleSL2Hom_inv]
      fin_cases i <;> fin_cases j <;> rfl
    intro i j; fin_cases i <;> fin_cases j <;> simp only [gl4U121Unit_val]
    all_goals try rfl
    all_goals
      change (s.inv * h.val) _ _ = _; rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hsinv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, hrow3, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
      first | linear_combination | linear_combination hd
  exact ⟨s, hs, u, ⟨huU, Subgroup.mul_mem _
    (Subgroup.inv_mem _ (gl4MiddleSL2_le_symplecticMirabolic R hs)) ⟨hsp, hfix⟩⟩, by simp [u]⟩

/-- Inclusion $U_{1,2,1}(R) \le N_4(R)$. -/
theorem gl4U121_le_maxUnipotent : gl4U121 R ≤ AutomorphicForm.maxUnipotentSubgroup R 4 := by
  intro u hu; rcases mem_gl4U121_iff_eq_unit.mp hu with ⟨x₁, x₂, y₁, y₂, z, rfl⟩
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun i j hij ↦ by subst hij; fin_cases i <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl,
    fun i j hij ↦ by subst hij; fin_cases i <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl⟩

/-- Inclusion $N = \{I_4 + t E_{2,3}\} \le N_4(R)$. -/
theorem gl4MiddleUnipotent_le_maxUnipotent :
    gl4MiddleUnipotent R ≤ AutomorphicForm.maxUnipotentSubgroup R 4 := by
  rintro _ ⟨t, rfl⟩
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun i j hij ↦ by subst hij; fin_cases i <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl,
    fun i j hij ↦ by subst hij; fin_cases i <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl⟩

/-- $N$ normalizes $U_{1,2,1}(R)$. -/
theorem gl4MiddleUnipotent_normalizes_gl4U121 {n u : GL (Fin 4) R} (hn : n ∈ gl4MiddleUnipotent R)
    (hu : u ∈ gl4U121 R) : n * u * n⁻¹ ∈ gl4U121 R :=
  gl4MiddleSL2_normalizes_gl4U121 R (gl4MiddleUnipotent_le_gl4MiddleSL2 R hn) hu

/-- $U_{1,2,1}(R) \cap N = \{1\}$. -/
theorem gl4U121_disjoint_gl4MiddleUnipotent : Disjoint (gl4U121 R) (gl4MiddleUnipotent R) := by
  rw [Subgroup.disjoint_def]; rintro g hu ⟨t, rfl⟩
  rcases mem_gl4U121_iff_eq_unit.mp hu with ⟨x₁, x₂, y₁, y₂, z, hEq⟩
  have h12 : t = 0 := by
    have h := congrFun (congrFun (congrArg (fun x : GL (Fin 4) R ↦ x.val) hEq) 1) 2
    simpa [gl4MiddleUnipotentUnit_val, gl4U121Unit_val] using h
  exact Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [gl4MiddleUnipotentUnit, h12]

/-- Semidirect product factorization $N_4(R) = U_{1,2,1}(R) \cdot N$. -/
theorem maxUnipotent_four_eq_mul {v : GL (Fin 4) R}
    (hv : v ∈ AutomorphicForm.maxUnipotentSubgroup R 4) :
    ∃ u ∈ gl4U121 R, ∃ n ∈ gl4MiddleUnipotent R, v = u * n := by
  let n : GL (Fin 4) R := gl4MiddleUnipotentUnit (v.val 1 2)
  have hn : n ∈ gl4MiddleUnipotent R := ⟨v.val 1 2, rfl⟩
  let u : GL (Fin 4) R := v * n⁻¹
  rcases Subgroup.mul_mem _ hv (Subgroup.inv_mem _ (gl4MiddleUnipotent_le_maxUnipotent R hn))
    with ⟨hd, hl, -, -⟩
  have hu12 : u.val 1 2 = 0 := by
    have hv11 : v.val 1 1 = 1 := hv.1 1 1 rfl
    change (v.val * n.inv) 1 2 = 0
    simp [n, gl4MiddleUnipotentUnit, Matrix.mul_apply, Fin.sum_univ_four, hv11]
  refine ⟨u, (mem_gl4U121_iff_eq_unit).mpr
    ⟨u.val 0 1, u.val 0 2, u.val 1 3, u.val 2 3, u.val 0 3, Units.ext <| Matrix.ext fun i j ↦ ?_⟩,
    n, hn, by simp [u]⟩
  fin_cases i <;> fin_cases j <;> simp only [gl4U121Unit_val]
  all_goals first | rfl | exact hu12 | exact hd _ _ rfl | exact hl _ _ (by decide)

section Rank4XiTorus
variable {R}

/-- The rank-4 character $\xi(u(x, y, z)) = \psi(x_1 + y_2)$ on $U_{1,2,1}(R)$. -/
def gl4XiChar (ψ : AddChar R ℂ) : gl4U121 R →* ℂ where
  toFun u := ψ (u.1.val 0 1 + u.1.val 2 3)
  map_one' := by simp [AddChar.map_zero_eq_one]
  map_mul' u v := by
    rcases mem_gl4U121_iff_eq_unit.mp u.2 with ⟨x₁, x₂, y₁, y₂, z, hu⟩
    rcases mem_gl4U121_iff_eq_unit.mp v.2 with ⟨x₁', x₂', y₁', y₂', z', hv⟩
    change ψ ((u.1.val * v.1.val) 0 1 + (u.1.val * v.1.val) 2 3) =
      ψ (u.1.val 0 1 + u.1.val 2 3) * ψ (v.1.val 0 1 + v.1.val 2 3)
    rw [hu, hv, ← AddChar.map_add_eq_mul]; congr 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, gl4U121Unit_val]; ring

lemma gl4XiChar_def (ψ : AddChar R ℂ) (u : gl4U121 R) :
    gl4XiChar ψ u = ψ (u.1.val 0 1 + u.1.val 2 3) := rfl

@[simp, grind =] lemma gl4XiChar_apply (ψ : AddChar R ℂ) (u : gl4U121 R) :
    gl4XiChar ψ u = ψ (u.1.val 0 1 + u.1.val 2 3) := rfl

/-- The character $\xi$ is trivial on $U' = U_{1,2,1}(R) \cap P(\mathrm{Sp}_4(R))$. -/
theorem gl4XiChar_eq_one_on_gl4U121CapMirabolic (ψ : AddChar R ℂ) (u : gl4U121CapMirabolic R) :
    gl4XiChar ψ ⟨u.1, u.2.1⟩ = 1 := by
  rcases mem_gl4U121_iff_eq_unit.mp u.2.1 with ⟨x₁, x₂, y₁, y₂, z, hu⟩
  have hrel := (gl4U121Unit_mem_gl4U121CapMirabolic_iff x₁ x₂ y₁ y₂ z).mp (hu ▸ u.2)
  rw [gl4XiChar_apply, hu]; simp [gl4U121Unit_val, hrel.2, AddChar.map_zero_eq_one]

/-- On $U_{1,2,1}(R)$, the split generic character $\psi_{2,2}$ restricts to $\xi$. -/
theorem splitGenericChar_two_two_eq_gl4XiChar (ψ : AddChar R ℂ) (u : gl4U121 R) :
    splitGenericChar 2 2 ψ ⟨u.1, gl4U121_le_maxUnipotent R u.2⟩ = gl4XiChar ψ u := by
  rw [splitGenericChar_apply, gl4XiChar_apply]; congr 1
  change splitSuperdiagSum 2 2 u.1.val = u.1.val 0 1 + u.1.val 2 3
  rw [splitSuperdiagSum_def, Fin.sum_univ_four]; simp [Finset.sum_filter, Fin.sum_univ_four]

/-- On $N = \{I_4 + t E_{2,3}\}$, the split generic character $\psi_{2,2}$ is trivial. -/
theorem splitGenericChar_two_two_eq_one_on_gl4MiddleUnipotent (ψ : AddChar R ℂ)
    (n : gl4MiddleUnipotent R) :
    splitGenericChar 2 2 ψ ⟨n.1, gl4MiddleUnipotent_le_maxUnipotent R n.2⟩ = 1 := by
  rcases n.2 with ⟨t, ht⟩; rw [splitGenericChar_apply]
  suffices splitSuperdiagSum 2 2 n.1.val = 0 by rw [this, AddChar.map_zero_eq_one]
  rw [splitSuperdiagSum_def, Fin.sum_univ_four]
  simp [Finset.sum_filter, Fin.sum_univ_four, ← ht, gl4MiddleUnipotentUnit_val]

/-- Every element of $N$ lies in $\mathrm{Stab}_{N_G(U)}(\xi)$. -/
theorem gl4MiddleUnipotent_le_charStabilizer (ψ : AddChar R ℂ) :
    gl4MiddleUnipotent R ≤ charStabilizerSubgroup (gl4U121 R) (gl4XiChar ψ) := by
  rintro n ⟨t, rfl⟩
  refine ⟨fun u ↦ gl4MiddleUnipotent_normalizes_gl4U121 R ⟨t, rfl⟩ u.2, fun u ↦ by
    simpa using gl4MiddleUnipotent_normalizes_gl4U121 R (Subgroup.inv_mem _ ⟨t, rfl⟩) u.2,
    fun u _ ↦ ?_⟩
  rcases mem_gl4U121_iff_eq_unit.mp u.2 with ⟨x₁, x₂, y₁, y₂, z, heq⟩
  rw [gl4XiChar_apply, gl4XiChar_apply]; congr 1
  change ((gl4MiddleUnipotentUnit t).val * u.1.val * (gl4MiddleUnipotentUnit t).inv) 0 1 +
    ((gl4MiddleUnipotentUnit t).val * u.1.val * (gl4MiddleUnipotentUnit t).inv) 2 3 =
    u.1.val 0 1 + u.1.val 2 3
  rw [heq]; simp [Matrix.mul_apply, gl4MiddleUnipotentUnit, gl4U121Unit_val]

/-- Torus element $a_t = \mathrm{diag}(t, 1, 1, t^{-1}) \in \mathrm{GL}_4(R)$. -/
def gl4TorusA (t : Rˣ) : GL (Fin 4) R :=
  diagUnit fun i : Fin 4 ↦ match i with | 0 => t | 1 => 1 | 2 => 1 | 3 => t⁻¹

/-- Torus element $s_t = \mathrm{diag}(1, t, t^{-1}, 1) \in S \le \mathrm{GL}_4(R)$. -/
def gl4TorusS (t : Rˣ) : GL (Fin 4) R :=
  diagUnit fun i : Fin 4 ↦ match i with | 0 => 1 | 1 => t | 2 => t⁻¹ | 3 => 1

/-- Torus element $d_t = a_t s_t = \mathrm{diag}(t, t, t^{-1}, t^{-1}) \in \mathrm{GL}_4(R)$. -/
def gl4TorusD (t : Rˣ) : GL (Fin 4) R :=
  diagUnit fun i : Fin 4 ↦ match i with | 0 => t | 1 => t | 2 => t⁻¹ | 3 => t⁻¹

@[simp, grind =] lemma gl4TorusA_inv (t : Rˣ) : (gl4TorusA t)⁻¹ = gl4TorusA t⁻¹ := by
  rw [gl4TorusA, diagUnit_inv]; congr 1; ext i; fin_cases i <;> simp

@[simp, grind =] lemma gl4TorusS_inv (t : Rˣ) : (gl4TorusS t)⁻¹ = gl4TorusS t⁻¹ := by
  rw [gl4TorusS, diagUnit_inv]; congr 1; ext i; fin_cases i <;> simp

@[simp, grind =] lemma gl4TorusD_inv (t : Rˣ) : (gl4TorusD t)⁻¹ = gl4TorusD t⁻¹ := by
  rw [gl4TorusD, diagUnit_inv]; congr 1; ext i; fin_cases i <;> simp

/-- Fundamental torus factorization $a_t s_t = d_t$. -/
@[simp, grind =] theorem gl4TorusA_mul_gl4TorusS (t : Rˣ) :
    gl4TorusA t * gl4TorusS t = gl4TorusD t := by
  apply Units.ext; rw [Units.val_mul, gl4TorusA, gl4TorusS, gl4TorusD, diagUnit_def, diagUnit_def,
    diagUnit_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

/-- The torus element $s_t$ lies in $S$. -/
theorem gl4TorusS_mem_gl4MiddleSL2 (t : Rˣ) : gl4TorusS t ∈ gl4MiddleSL2 R := by
  let M : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨Matrix.diagonal fun i : Fin 2 ↦ match i with | 0 => (t : R) | 1 => ((t⁻¹ : Rˣ) : R), by simp⟩
  exact ⟨M, Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [gl4MiddleSL2Hom, gl4TorusS, diagUnit_val_apply, M]⟩

/-- The torus element $s_t$ normalizes $N = \{I_4 + x E_{2,3}\}$. -/
theorem gl4TorusS_normalizes_gl4MiddleUnipotent (t : Rˣ) {n : GL (Fin 4) R}
    (hn : n ∈ gl4MiddleUnipotent R) :
    (gl4TorusS t)⁻¹ * n * gl4TorusS t ∈ gl4MiddleUnipotent R := by
  rcases hn with ⟨x, rfl⟩
  refine ⟨((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) * x, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  rw [show (gl4TorusS t)⁻¹ * gl4MiddleUnipotentUnit x * gl4TorusS t =
      gl4TorusS t⁻¹ * gl4MiddleUnipotentUnit x * (gl4TorusS t⁻¹)⁻¹ by simp,
    gl4TorusS, diagUnit_conj_apply]
  fin_cases i <;> fin_cases j <;> simp [gl4MiddleUnipotentUnit_val]; ring

/-- The torus element $a_t$ commutes with every element of $S$. -/
theorem gl4TorusA_comm_gl4MiddleSL2 (t : Rˣ) {s : GL (Fin 4) R} (hs : s ∈ gl4MiddleSL2 R) :
    gl4TorusA t * s = s * gl4TorusA t := by
  rcases hs with ⟨M, rfl⟩; apply Units.ext; ext i j
  rw [gl4TorusA, diagUnit_mul_apply, mul_diagUnit_apply]
  fin_cases i <;> fin_cases j <;> simp [gl4MiddleSL2Hom_val]

private lemma diagUnit_conj_gl4U121Unit (d : Fin 4 → Rˣ) (x₁ x₂ y₁ y₂ z : R) :
    diagUnit d * gl4U121Unit x₁ x₂ y₁ y₂ z * (diagUnit d)⁻¹ =
      gl4U121Unit ((d 0 : R) * x₁ * ((d 1)⁻¹ : Rˣ)) ((d 0 : R) * x₂ * ((d 2)⁻¹ : Rˣ))
        ((d 1 : R) * y₁ * ((d 3)⁻¹ : Rˣ)) ((d 2 : R) * y₂ * ((d 3)⁻¹ : Rˣ))
        ((d 0 : R) * z * ((d 3)⁻¹ : Rˣ)) := by
  apply Units.ext; ext i j; rw [diagUnit_conj_apply]
  fin_cases i <;> fin_cases j <;> simp [gl4U121Unit_val]

/-- The torus element $a_t$ normalizes $U = U_{1,2,1}(R)$. -/
theorem gl4TorusA_normalizes_gl4U121 (t : Rˣ) {u : GL (Fin 4) R} (hu : u ∈ gl4U121 R) :
    gl4TorusA t * u * (gl4TorusA t)⁻¹ ∈ gl4U121 R := by
  rcases mem_gl4U121_iff_eq_unit.mp hu with ⟨_, _, _, _, _, rfl⟩
  rw [gl4TorusA, diagUnit_conj_gl4U121Unit]; exact mem_gl4U121_iff_eq_unit.mpr ⟨_, _, _, _, _, rfl⟩

/-- The torus element $a_t$ normalizes $U' = U_{1,2,1}(R) \cap P(\mathrm{Sp}_4(R))$. -/
theorem gl4TorusA_normalizes_gl4U121CapMirabolic (t : Rˣ) {u : GL (Fin 4) R}
    (hu : u ∈ gl4U121CapMirabolic R) :
    gl4TorusA t * u * (gl4TorusA t)⁻¹ ∈ gl4U121CapMirabolic R := by
  rcases mem_gl4U121_iff_eq_unit.mp hu.1 with ⟨x₁, x₂, y₁, y₂, z, heq⟩
  have hrel := (gl4U121Unit_mem_gl4U121CapMirabolic_iff x₁ x₂ y₁ y₂ z).mp (heq ▸ hu)
  rw [heq, gl4TorusA, diagUnit_conj_gl4U121Unit, gl4U121Unit_mem_gl4U121CapMirabolic_iff]
  simp only [inv_inv, inv_one, Units.val_one, one_mul, mul_one, hrel.1, hrel.2]
  exact ⟨mul_comm _ _, by ring⟩

/-- The torus element $a_t$ normalizes $P(\mathrm{Sp}_4(R))$. -/
theorem gl4TorusA_normalizes_symplecticMirabolic (t : Rˣ) {h : GL (Fin 4) R}
    (hh : h ∈ symplecticMirabolic R 2) :
    gl4TorusA t * h * (gl4TorusA t)⁻¹ ∈ symplecticMirabolic R 2 := by
  rcases symplecticMirabolic_two_eq_mul R hh with ⟨s, hs, u, hu, rfl⟩
  rw [show gl4TorusA t * (s * u) * (gl4TorusA t)⁻¹ = s * (gl4TorusA t * u * (gl4TorusA t)⁻¹) by
    rw [← mul_assoc, gl4TorusA_comm_gl4MiddleSL2 t hs]; group]
  exact Subgroup.mul_mem _ (gl4MiddleSL2_le_symplecticMirabolic R hs)
    (gl4U121CapMirabolic_le_symplecticMirabolic R (gl4TorusA_normalizes_gl4U121CapMirabolic t hu))

/-- The torus element $d_t = \mathrm{diag}(t, t, t^{-1}, t^{-1})$ normalizes $U_{1,2,1}(R)$ and
fixes $\xi$. -/
theorem gl4TorusD_mem_charStabilizer_xi (ψ : AddChar R ℂ) (t : Rˣ) :
    gl4TorusD t ∈ charStabilizerSubgroup (gl4U121 R) (gl4XiChar ψ) := by
  have hnorm (s : Rˣ) {u : GL (Fin 4) R} (hu : u ∈ gl4U121 R) :
      gl4TorusD s * u * (gl4TorusD s)⁻¹ ∈ gl4U121 R := by
    rcases mem_gl4U121_iff_eq_unit.mp hu with ⟨_, _, _, _, _, rfl⟩
    rw [gl4TorusD, diagUnit_conj_gl4U121Unit]
    exact mem_gl4U121_iff_eq_unit.mpr ⟨_, _, _, _, _, rfl⟩
  refine ⟨fun u ↦ hnorm t u.2, fun u ↦ by simpa using hnorm t⁻¹ u.2, fun u _ ↦ ?_⟩
  rcases mem_gl4U121_iff_eq_unit.mp u.2 with ⟨x₁, x₂, y₁, y₂, z, heq⟩
  rw [gl4XiChar_apply, gl4XiChar_apply]; congr 1
  change (gl4TorusD t * u.1 * (gl4TorusD t)⁻¹).val 0 1 +
    (gl4TorusD t * u.1 * (gl4TorusD t)⁻¹).val 2 3 = u.1.val 0 1 + u.1.val 2 3
  rw [heq, gl4TorusD, diagUnit_conj_gl4U121Unit]
  simp only [gl4U121Unit_val, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, inv_inv]
  rw [mul_right_comm (t : R) x₁, t.mul_inv, one_mul, mul_right_comm ((t⁻¹ : Rˣ) : R) y₂,
    t.inv_mul, one_mul]
end Rank4XiTorus
end Rank4Ring

section Rank4CliffordAlg
variable {F : Type u} [Field F]

/-- The subgroup $N \le S$ viewing `gl4MiddleUnipotent F` inside `gl4MiddleSL2 F`. -/
def gl4SubgroupNInS (K : Type*) [Field K] : Subgroup (gl4MiddleSL2 K) :=
  (gl4MiddleUnipotent K).subgroupOf (gl4MiddleSL2 K)

lemma gl4SubgroupNInS_def (K : Type*) [Field K] :
    gl4SubgroupNInS K = (gl4MiddleUnipotent K).subgroupOf (gl4MiddleSL2 K) := rfl

/-- Inclusion $N \to \mathrm{Stab}_{N_G(U)}(\xi)$. -/
def gl4NToCharStab (K : Type*) [Field K] (ψ : AddChar K ℂ) :
    gl4SubgroupNInS K →* charStabilizerSubgroup (gl4U121 K) (gl4XiChar ψ) where
  toFun n := ⟨n.1.1, gl4MiddleUnipotent_le_charStabilizer ψ n.2⟩
  map_one' := rfl; map_mul' _ _ := rfl

/-- Inclusion $S \to \mathrm{Stab}_{N_G(U')}(\mathbf{1})$. -/
def gl4SToCharStabUPrime (K : Type*) [Field K] :
    gl4MiddleSL2 K →* charStabilizerSubgroup (gl4U121CapMirabolic K) 1 where
  toFun s := ⟨s.1, fun u ↦ gl4MiddleSL2_normalizes_gl4U121CapMirabolic K s.2 u.2, fun u ↦ by
    simpa [inv_inv] using
      gl4MiddleSL2_normalizes_gl4U121CapMirabolic K (Subgroup.inv_mem _ s.2) u.2, fun _ _ ↦ rfl⟩
  map_one' := rfl; map_mul' _ _ := rfl

/-- Inclusion $S \to \mathrm{Stab}_{N_G(U)}(\mathbf{1})$. -/
def gl4SToCharStabU (K : Type*) [Field K] :
    gl4MiddleSL2 K →* charStabilizerSubgroup (gl4U121 K) 1 where
  toFun s := ⟨s.1, fun u ↦ gl4MiddleSL2_normalizes_gl4U121 K s.2 u.2, fun u ↦ by
    simpa [inv_inv] using
      gl4MiddleSL2_normalizes_gl4U121 K (Subgroup.inv_mem _ s.2) u.2, fun _ _ ↦ rfl⟩
  map_one' := rfl; map_mul' _ _ := rfl

/-- The torus element $s_t = \mathrm{diag}(1, t, t^{-1}, 1)$ viewed as an element of $S$. -/
def gl4TorusSInS (t : Fˣ) : gl4MiddleSL2 F := ⟨gl4TorusS t, gl4TorusS_mem_gl4MiddleSL2 t⟩
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
/-- The $N$-representation on $\tau = \sigma_{U,\xi}$. -/
def gl4MiddleUnipotentAction (ψ : AddChar F ℂ) (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4SubgroupNInS F) (twistedCoinvariants (gl4U121 F) (gl4XiChar ψ) σ) :=
  (twistedCoinvariantsAction (gl4U121 F) (gl4XiChar ψ) σ).comp (gl4NToCharStab F ψ)

/-- The $S$-representation on the $U'$-coinvariants $\sigma_{U'}$. -/
def gl4UPrimeCoinvRep (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4MiddleSL2 F) (twistedCoinvariants (gl4U121CapMirabolic F) 1 σ) :=
  (twistedCoinvariantsAction (gl4U121CapMirabolic F) 1 σ).comp (gl4SToCharStabUPrime F)

/-- The $S$-representation on the $U$-coinvariants $\sigma_U$. -/
def gl4UCoinvRep (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4MiddleSL2 F) (twistedCoinvariants (gl4U121 F) 1 σ) :=
  (twistedCoinvariantsAction (gl4U121 F) 1 σ).comp (gl4SToCharStabU F)

/-- Canonical surjective $S$-intertwining quotient map $\sigma_{U'} \to \sigma_U$. -/
def gl4UPrimeToU (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation.IntertwiningMap (gl4UPrimeCoinvRep σ) (gl4UCoinvRep σ) where
  toLinearMap := Submodule.factor <| by
    rw [twistedCoinvariantsSubmodule_def, twistedCoinvariantsSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩; exact sub_mem_twistedCoinvariantsSubmodule (gl4U121 F) 1 σ ⟨u.1, u.2.1⟩ v
  isIntertwining' _ := by apply Submodule.linearMap_qext; apply LinearMap.ext; intro _; rfl

/-- The canonical quotient map `gl4UPrimeToU σ : σ_{U'} → σ_U` is surjective. -/
theorem gl4UPrimeToU_surjective (σ : Representation ℂ (GL (Fin 4) F) V) :
    Function.Surjective (gl4UPrimeToU σ) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y; exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Induced action of $a_t = \mathrm{diag}(t, 1, 1, t^{-1})$ on $\sigma_{U'}$. -/
def gl4TorusAActionUPrime (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ) :
    twistedCoinvariants (gl4U121CapMirabolic F) 1 σ →ₗ[ℂ]
      twistedCoinvariants (gl4U121CapMirabolic F) 1 σ :=
  twistedCoinvariantsAction (gl4U121CapMirabolic F) 1 σ
    ⟨gl4TorusA t, fun u ↦ gl4TorusA_normalizes_gl4U121CapMirabolic t u.2, fun u ↦ by
      simpa using gl4TorusA_normalizes_gl4U121CapMirabolic t⁻¹ u.2, fun _ _ ↦ rfl⟩

/-- Induced action of $d_t = \mathrm{diag}(t, t, t^{-1}, t^{-1})$ on $\tau = \sigma_{U,\xi}$. -/
def gl4TorusDActionXi (ψ : AddChar F ℂ) (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ) :
    twistedCoinvariants (gl4U121 F) (gl4XiChar ψ) σ →ₗ[ℂ]
      twistedCoinvariants (gl4U121 F) (gl4XiChar ψ) σ :=
  twistedCoinvariantsAction (gl4U121 F) (gl4XiChar ψ) σ
    ⟨gl4TorusD t, gl4TorusD_mem_charStabilizer_xi ψ t⟩
end Rank4CliffordAlg

section Rank4CliffordTop
open Representation in
section
variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The compactly induced $S$-representation $\mathrm{c\text{-}Ind}_N^S(\sigma_{U,\xi})$. -/
def gl4CliffordInd (ψ : AddChar F ℂ) (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4MiddleSL2 F)
      (compactSmoothIndSubmodule (gl4SubgroupNInS F) (gl4MiddleUnipotentAction ψ σ)) :=
  compactSmoothInd (gl4SubgroupNInS F) (gl4MiddleUnipotentAction ψ σ)

/-- The Clifford-model $a_t$-operator $f \mapsto \bigl(s \mapsto \tau(d_t)\, f(s_t^{-1} s)\bigr)$
on $\mathrm{c\text{-}Ind}_N^S(\sigma_{U,\xi})$. -/
def gl4CliffordTorusA (ψ : AddChar F ℂ) (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ) :
    compactSmoothIndSubmodule (gl4SubgroupNInS F) (gl4MiddleUnipotentAction ψ σ) →ₗ[ℂ]
    compactSmoothIndSubmodule (gl4SubgroupNInS F) (gl4MiddleUnipotentAction ψ σ) where
  toFun f :=
    ⟨fun s ↦ gl4TorusDActionXi ψ σ t (f.1 ((gl4TorusSInS t)⁻¹ * s)), by
      obtain ⟨⟨hL, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp f.2
      refine ⟨⟨fun n s ↦ ?_, U, fun k hk s ↦ by
        change gl4TorusDActionXi ψ σ t (f.1 ((gl4TorusSInS t)⁻¹ * (s * k))) = _
        rw [← mul_assoc, hR k hk]⟩,
        (fun c ↦ gl4TorusSInS t * c) '' C, hC.image (continuous_const_mul _), fun s hs ↦ ?_⟩
      · let n' : gl4SubgroupNInS F :=
          ⟨(gl4TorusSInS t)⁻¹ * n.1 * gl4TorusSInS t, gl4TorusS_normalizes_gl4MiddleUnipotent t n.2⟩
        dsimp only
        rw [show (gl4TorusSInS t)⁻¹ * (n.1 * s) = n'.1 * ((gl4TorusSInS t)⁻¹ * s) by
          dsimp only [n']; group, hL n' ((gl4TorusSInS t)⁻¹ * s)]
        let act := twistedCoinvariantsAction (gl4U121 F) (gl4XiChar ψ) σ
        let dt : charStabilizerSubgroup (gl4U121 F) (gl4XiChar ψ) :=
          ⟨gl4TorusD t, gl4TorusD_mem_charStabilizer_xi ψ t⟩
        change act dt (act (gl4NToCharStab F ψ n') _) = act (gl4NToCharStab F ψ n) (act dt _)
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; congr 2
        apply Subtype.ext
        change gl4TorusD t * ((gl4TorusS t)⁻¹ * n.1.1 * gl4TorusS t) = n.1.1 * gl4TorusD t
        rw [← gl4TorusA_mul_gl4TorusS t]
        calc gl4TorusA t * gl4TorusS t * ((gl4TorusS t)⁻¹ * n.1.1 * gl4TorusS t)
              = (gl4TorusA t * n.1.1) * gl4TorusS t := by group
          _ = (n.1.1 * gl4TorusA t) * gl4TorusS t := by rw [gl4TorusA_comm_gl4MiddleSL2 t n.1.2]
          _ = n.1.1 * (gl4TorusA t * gl4TorusS t) := by group
      · have hne : f.1 ((gl4TorusSInS t)⁻¹ * s) ≠ 0 := fun h0 ↦ hs (by simp [h0])
        rcases Set.mem_mul.mp (hsupp hne) with ⟨n', hn', c, hc, hnc⟩
        refine Set.mem_mul.mpr ⟨gl4TorusSInS t * n' * (gl4TorusSInS t)⁻¹, ?_,
          gl4TorusSInS t * c, ⟨c, hc, rfl⟩, by
            rw [show gl4TorusSInS t * n' * (gl4TorusSInS t)⁻¹ * (gl4TorusSInS t * c) =
              gl4TorusSInS t * (n' * c) by group, hnc]; group⟩
        change gl4TorusS t * n'.1 * (gl4TorusS t)⁻¹ ∈ gl4MiddleUnipotent F
        simpa using gl4TorusS_normalizes_gl4MiddleUnipotent t⁻¹ hn'⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c f := Subtype.ext <| funext fun s ↦ map_smul (gl4TorusDActionXi ψ σ t) c _

@[simp, grind =] lemma coe_gl4CliffordTorusA_apply (ψ : AddChar F ℂ)
    (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ)
    (f : compactSmoothIndSubmodule (gl4SubgroupNInS F) (gl4MiddleUnipotentAction ψ σ))
    (s : gl4MiddleSL2 F) :
    (gl4CliffordTorusA ψ σ t f : gl4MiddleSL2 F →
      twistedCoinvariants (gl4U121 F) (gl4XiChar ψ) σ) s =
      gl4TorusDActionXi ψ σ t (f.1 ((gl4TorusSInS t)⁻¹ * s)) := rfl
end
end Rank4CliffordTop

/-! ### Section 3: Unconditional base cases and nontrivial separation witnesses -/

section BaseCasesAndWitnesses

/-- **Base Case (under standard Lean axioms) ($n = 1$ Dijols--Prasad Klingen criterion)**: since
$P(\mathrm{Sp}_2(F)) = N_2(F)$ and $\psi_{\emptyset} = \mathbf{1}_{N_2}$, the Klingen criterion
holds unconditionally. -/
theorem dijolsPrasad_klingen_base_one {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin (2 * 1)) F) V)
    (hdist : IsTrivDistinguished (symplecticMirabolic F 1) σ) :
    ∃ ε : Fin (1 - 1) → Bool,
      IsDistinguished (AutomorphicForm.maxUnipotentSubgroup F (2 * 1))
        (klingenUnipotentChar 1 ψ ε) σ :=
  ⟨fun i ↦ Fin.elim0 i, by
    rw [klingenUnipotentChar_one, ← isTrivDistinguished_iff,
      ← symplecticMirabolic_one_eq_maxUnipotent F]; exact hdist⟩

/-- `[Nontrivial]` separation witness for `gl4U121CapMirabolic`: over any nontrivial commutative
ring $R$, $u(1, 0, 0, -1, 0) \in U'$ whereas $u(1, 0, 0, 0, 0) \notin U'$. -/
theorem gl4U121CapMirabolic_nontrivial_witness (R : Type*) [CommRing R] [Nontrivial R] :
    gl4U121Unit (1 : R) 0 0 (-1) 0 ∈ gl4U121CapMirabolic R ∧
      gl4U121Unit (1 : R) 0 0 0 0 ∉ gl4U121CapMirabolic R := by
  rw [gl4U121Unit_mem_gl4U121CapMirabolic_iff, gl4U121Unit_mem_gl4U121CapMirabolic_iff]
  exact ⟨⟨rfl, rfl⟩, fun h ↦ zero_ne_one (neg_eq_zero.mp h.2.symm).symm⟩

/-- `[Nontrivial]` separation witness for `klingenUnipotentChar` at $n = 2$: for any nontrivial
additive character $\psi$ on a commutative ring $R$, the all-`false` selector yields the trivial
character `1`, while the all-`true` selector yields a nontrivial character on $N_4(R)$. -/
theorem klingenUnipotentChar_nontrivial_two {R : Type*} [CommRing R] {ψ : AddChar R ℂ}
    (hψ : ∃ x : R, ψ x ≠ 1) :
    klingenUnipotentChar 2 ψ (fun _ ↦ false) = 1 ∧
      klingenUnipotentChar 2 ψ (fun _ ↦ true) ≠ 1 := by
  refine ⟨klingenUnipotentChar_false 2 ψ, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hψ
  let u : AutomorphicForm.maxUnipotentSubgroup R 4 :=
    ⟨gl4U121Unit x 0 0 0 0,
      gl4U121_le_maxUnipotent R (mem_gl4U121_iff_eq_unit.mpr ⟨x, 0, 0, 0, 0, rfl⟩)⟩
  have heval : ψ x = 1 := by
    have h1 := DFunLike.congr_fun h u
    rw [klingenUnipotentChar_apply, MonoidHom.one_apply, klingenSuperdiagSum_def] at h1
    simpa [u, gl4U121Unit_val] using h1
  exact hx heval

end BaseCasesAndWitnesses

end PadicGL
