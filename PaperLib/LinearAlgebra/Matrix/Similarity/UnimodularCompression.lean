module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Unimodular Vector Compression over Principal Ideal Domains

This module establishes unimodular column and row vector compression over an arbitrary principal
ideal domain `R`, together with its block-diagonal conjugation corollary compressing the
off-diagonal entries of the first column of a matrix into position `(1, 0)`.

## Main declarations

- `PaperLib.Matrix.exists_gl_mulVec_eq_single_zero`: for `1 ≤ m` and `v : Fin m → R` over a PID `R`,
  there exist `g : R` and `U : GL (Fin m) R` with `Ideal.span {g} = Ideal.span (Set.range v)` and
  `U *ᵥ v = Pi.single ⟨0, hm⟩ g`.
- `PaperLib.Matrix.exists_mulVec_gl_inv_eq_single_zero`: dual unimodular row compression over a
  PID `R`.
- `PaperLib.Matrix.exists_gl_conj_colZero_eq_single_zero`: for `1 ≤ m` and
  `M : Matrix (Fin (m + 1)) (Fin (m + 1)) R`, conjugation by a block-diagonal `GL (Fin (m + 1)) R`
  element fixes `M 0 0` and compresses `(M i.succ 0)_{i : Fin m}` into `Pi.single ⟨0, hm⟩ g`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section UnimodularCompression

private def liftSuccMat {m : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ P i j)))

private lemma liftSuccMat_one {m : ℕ} {R : Type*} [Zero R] [One R] :
    liftSuccMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · simp [liftSuccMat, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · simp [liftSuccMat, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
  · simp [liftSuccMat, Matrix.one_apply]

private lemma liftSuccMat_mul {m : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin m) (Fin m) R) :
    liftSuccMat P * liftSuccMat Q = liftSuccMat (P * Q) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftSuccMat, Matrix.mul_apply]

private def liftSuccGL' {m : ℕ} {R : Type*} [Semiring R] (g : GL (Fin m) R) :
    GL (Fin (m + 1)) R where
  val := liftSuccMat (g : Matrix (Fin m) (Fin m) R)
  inv := liftSuccMat ((g⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)
  val_inv := by rw [liftSuccMat_mul, Units.mul_inv, liftSuccMat_one]
  inv_val := by rw [liftSuccMat_mul, Units.inv_mul, liftSuccMat_one]

private lemma liftSuccGL'_mulVec {m : ℕ} {R : Type*} [Semiring R] (g : GL (Fin m) R)
    (v : Fin (m + 1) → R) :
    (liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ v =
      Fin.cases (v 0) ((g : Matrix (Fin m) (Fin m) R) *ᵥ fun i ↦ v i.succ) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [liftSuccGL', liftSuccMat, mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [liftSuccGL', liftSuccMat, mulVec, dotProduct, Fin.sum_univ_succ]

private lemma liftSuccGL'_conj_colZero {m : ℕ} {R : Type*} [Semiring R] (g : GL (Fin m) R)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun i : Fin (m + 1) ↦
      ((liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
        (((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R)) i 0) =
      Fin.cases (M 0 0) ((g : Matrix (Fin m) (Fin m) R) *ᵥ fun i ↦ M i.succ 0) := by
  have hinv_e0 :
      (((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ
        Pi.single 0 1 = Pi.single 0 1 := by
    change liftSuccMat ((g⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) *ᵥ Pi.single 0 1 =
      Pi.single 0 1
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
      simp [liftSuccMat, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_succ]
  have hMe0 : M *ᵥ (Pi.single 0 1 : Fin (m + 1) → R) = fun i ↦ M i 0 := by
    ext i
    simp [mulVec, dotProduct, Fin.sum_univ_succ]
  have hcol :
      (fun i : Fin (m + 1) ↦
        ((liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
          (((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) R)) i 0) =
      (liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ
        (M *ᵥ ((((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ Pi.single 0 1)) := by
    calc
      (fun i : Fin (m + 1) ↦
          ((liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
            (((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) R)) i 0) =
        ((liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
          (((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) R)) *ᵥ Pi.single 0 1 := by
          ext i; simp [mulVec, dotProduct, Fin.sum_univ_succ]
      _ = (liftSuccGL' g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ
            (M *ᵥ ((((liftSuccGL' g)⁻¹ : GL (Fin (m + 1)) R) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ Pi.single 0 1)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hcol, hinv_e0, hMe0, liftSuccGL'_mulVec]

private def topTwoVec {k : ℕ} {R : Type*} [Zero R] (x y : R) : Fin (k + 3) → R :=
  Fin.cases x (Fin.cases y (fun _ ↦ 0))

private lemma topTwoVec_zero {k : ℕ} {R : Type*} [Zero R] (x y : R) :
    topTwoVec (k := k) x y 0 = x := rfl

private lemma topTwoVec_one {k : ℕ} {R : Type*} [Zero R] (x y : R) :
    topTwoVec (k := k) x y 1 = y := rfl

private lemma topTwoVec_succ_succ {k : ℕ} {R : Type*} [Zero R] (x y : R) (i : Fin (k + 1)) :
    topTwoVec (k := k) x y i.succ.succ = 0 := rfl

private def liftTopTwoMat {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (k + 3)) (Fin (k + 3)) R :=
  Matrix.of
    (Fin.cases (topTwoVec (P 0 0) (P 0 1))
      (Fin.cases (topTwoVec (P 1 0) (P 1 1))
        (fun i ↦ Fin.cases 0 (Fin.cases 0 (fun j ↦ if i = j then 1 else 0)))))

private lemma liftTopTwoMat_zero_row {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) :
    liftTopTwoMat (k := k) P 0 = topTwoVec (P 0 0) (P 0 1) := rfl

private lemma liftTopTwoMat_one_row {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) :
    liftTopTwoMat (k := k) P 1 = topTwoVec (P 1 0) (P 1 1) := rfl

private lemma liftTopTwoMat_succ_succ_zero {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) (i : Fin (k + 1)) :
    liftTopTwoMat (k := k) P i.succ.succ 0 = 0 := rfl

private lemma liftTopTwoMat_succ_succ_one {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) (i : Fin (k + 1)) :
    liftTopTwoMat (k := k) P i.succ.succ 1 = 0 := rfl

private lemma liftTopTwoMat_succ_succ_succ_succ {k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin 2) (Fin 2) R) (i j : Fin (k + 1)) :
    liftTopTwoMat (k := k) P i.succ.succ j.succ.succ = if i = j then 1 else 0 := rfl

private lemma liftTopTwoMat_one {k : ℕ} {R : Type*} [Zero R] [One R] :
    liftTopTwoMat (k := k) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i' ↦ ?_)) i
  · refine Fin.cases rfl (Fin.cases rfl (fun j' ↦ ?_)) j
    rw [liftTopTwoMat_zero_row, topTwoVec_succ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]
  · refine Fin.cases rfl (Fin.cases rfl (fun j' ↦ ?_)) j
    rw [Fin.succ_zero_eq_one, liftTopTwoMat_one_row, topTwoVec_succ_succ,
      Matrix.one_apply_ne (fun h ↦ absurd (congrArg Fin.val h) (by simp))]
  · refine Fin.cases ?_ (Fin.cases ?_ (fun j' ↦ ?_)) j
    · rw [liftTopTwoMat_succ_succ_zero, Matrix.one_apply_ne (Fin.succ_ne_zero _)]
    · rw [Fin.succ_zero_eq_one, liftTopTwoMat_succ_succ_one,
        Matrix.one_apply_ne (fun h ↦ absurd (congrArg Fin.val h) (by simp))]
    · rw [liftTopTwoMat_succ_succ_succ_succ, Matrix.one_apply]
      by_cases hij : i' = j'
      · subst hij; simp
      · simp [hij]

private lemma liftTopTwoMat_mul {k : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin 2) (Fin 2) R) :
    liftTopTwoMat (k := k) P * liftTopTwoMat Q = liftTopTwoMat (P * Q) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i' ↦ ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j' ↦ ?_)) j <;>
    simp [liftTopTwoMat_zero_row, liftTopTwoMat_one_row, liftTopTwoMat_succ_succ_zero,
      liftTopTwoMat_succ_succ_one, liftTopTwoMat_succ_succ_succ_succ,
      topTwoVec_zero, topTwoVec_one, topTwoVec_succ_succ, Matrix.mul_apply, Fin.sum_univ_two]

private def liftTopTwoGL {k : ℕ} {R : Type*} [Semiring R] (g : GL (Fin 2) R) :
    GL (Fin (k + 3)) R where
  val := liftTopTwoMat (g : Matrix (Fin 2) (Fin 2) R)
  inv := liftTopTwoMat ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
  val_inv := by rw [liftTopTwoMat_mul, Units.mul_inv, liftTopTwoMat_one]
  inv_val := by rw [liftTopTwoMat_mul, Units.inv_mul, liftTopTwoMat_one]

private lemma liftTopTwoGL_mulVec_of_tail_zero {k : ℕ} {R : Type*} [Semiring R]
    (g : GL (Fin 2) R) (a b : R) :
    (liftTopTwoGL (k := k) g : Matrix (Fin (k + 3)) (Fin (k + 3)) R) *ᵥ
        Fin.cases a (Pi.single 0 b) =
      Fin.cases (((g : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b]) 0)
        (Pi.single 0 (((g : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b]) 1)) := by
  have hc1 (x y : R) : Fin.cases x (Pi.single 0 y) (1 : Fin (k + 3)) = y := rfl
  ext i
  rw [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i' ↦ ?_)) i <;>
    simp [hc1, liftTopTwoGL, liftTopTwoMat_zero_row, liftTopTwoMat_one_row,
      liftTopTwoMat_succ_succ_zero, liftTopTwoMat_succ_succ_one, liftTopTwoMat_succ_succ_succ_succ,
      topTwoVec_zero, topTwoVec_one, topTwoVec_succ_succ, mulVec, dotProduct, Fin.sum_univ_two]

private lemma exists_gl_mulVec_finTwo {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (v : Fin 2 → R) :
    ∃ (g : R) (U : GL (Fin 2) R),
      Ideal.span {g} = Ideal.span (Set.range v) ∧
      (U : Matrix (Fin 2) (Fin 2) R) *ᵥ v = Pi.single 0 g := by
  let I : Ideal R := Ideal.span (Set.range v)
  let g : R := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  by_cases hg0 : g = 0
  · refine ⟨0, 1, hg0 ▸ hg_span, ?_⟩
    have hbot : I = ⊥ := by rw [← hg_span, hg0, Ideal.span_singleton_eq_bot]
    have hv0 : v 0 = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span ⟨0, rfl⟩)
    have hv1 : v 1 = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span ⟨1, rfl⟩)
    ext i; fin_cases i <;> simp [hv0, hv1]
  · have hv0_mem : v 0 ∈ Ideal.span {g} := hg_span ▸ Ideal.subset_span ⟨0, rfl⟩
    have hv1_mem : v 1 ∈ Ideal.span {g} := hg_span ▸ Ideal.subset_span ⟨1, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hv0_mem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hv1_mem
    have hg_mem : g ∈ Ideal.span {g * a, g * b} := by
      have hg_in_I : g ∈ I := hg_span ▸ Ideal.subset_span (Set.mem_singleton g)
      have hsub : I ≤ Ideal.span {g * a, g * b} := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ha ▸ Ideal.subset_span (by simp)
        · exact hb ▸ Ideal.subset_span (by simp)
      exact hsub hg_in_I
    rw [Ideal.mem_span_pair] at hg_mem
    rcases hg_mem with ⟨r, s, hrs⟩
    have hrs1 : r * a + s * b = 1 := mul_left_cancel₀ hg0 <| by
      calc
        g * (r * a + s * b) = r * (g * a) + s * (g * b) := by ring
        _ = g * 1 := by rw [hrs, mul_one]
    let Umat : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![r, s], ![-b, a]]
    let Vmat : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, -s], ![b, r]]
    have hUV : Umat * Vmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          Matrix.one_apply_eq]
      · exact hrs1
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · calc
          -b * -s + a * r = r * a + s * b := by ring
          _ = 1 := hrs1
    have hVU : Vmat * Umat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          Matrix.one_apply_eq]
      · calc
          a * r + -s * -b = r * a + s * b := by ring
          _ = 1 := hrs1
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · calc
          b * s + r * a = r * a + s * b := by ring
          _ = 1 := hrs1
    let U : GL (Fin 2) R := ⟨Umat, Vmat, hUV, hVU⟩
    refine ⟨g, U, hg_span, ?_⟩
    ext i; fin_cases i
    · change (Umat *ᵥ v) 0 = g
      simp only [Umat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
      calc
        r * (g * a) + s * (g * b) = g * (r * a + s * b) := by ring
        _ = g := by rw [hrs1, mul_one]
    · change (Umat *ᵥ v) 1 = 0
      simp only [Umat, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
      ring

private lemma exists_gl_mulVec_fin_succ {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ (k : ℕ) (v : Fin (k + 1) → R),
      ∃ (g : R) (U : GL (Fin (k + 1)) R),
        Ideal.span {g} = Ideal.span (Set.range v) ∧
        (U : Matrix (Fin (k + 1)) (Fin (k + 1)) R) *ᵥ v = Pi.single 0 g
  | 0, v => by
    refine ⟨v 0, 1, ?_, ?_⟩
    · congr 1; ext x; simp [Fin.eq_zero, eq_comm]
    · ext i; rw [Fin.eq_zero i]; simp
  | 1, v => exists_gl_mulVec_finTwo v
  | k + 2, v => by
    obtain ⟨h, U₁, hh_span, hU₁⟩ :=
      exists_gl_mulVec_fin_succ (k + 1) (fun i : Fin (k + 2) ↦ v i.succ)
    obtain ⟨g, U₂, hg_span, hU₂⟩ := exists_gl_mulVec_finTwo ![v 0, h]
    let U : GL (Fin (k + 3)) R := liftTopTwoGL U₂ * liftSuccGL' U₁
    refine ⟨g, U, ?_, ?_⟩
    · have hspan_eq :
          Ideal.span (Set.range (![v 0, h] : Fin 2 → R)) = Ideal.span (Set.range v) := by
        apply le_antisymm
        · refine Ideal.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Ideal.subset_span ⟨0, rfl⟩
          · have hh_mem : h ∈ Ideal.span (Set.range fun j : Fin (k + 2) ↦ v j.succ) :=
              hh_span ▸ Ideal.subset_span (Set.mem_singleton h)
            exact Ideal.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩) hh_mem
        · refine Ideal.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact Ideal.subset_span ⟨(0 : Fin 2), rfl⟩
          · have hvj : v j.succ ∈ Ideal.span {h} :=
              hh_span.symm ▸ Ideal.subset_span ⟨j, rfl⟩
            exact Ideal.span_mono (by rintro _ rfl; exact ⟨(1 : Fin 2), rfl⟩) hvj
      exact hg_span.trans hspan_eq
    · have hU_val :
          (U : Matrix (Fin (k + 3)) (Fin (k + 3)) R) =
            (liftTopTwoGL (k := k) U₂ : Matrix _ _ R) *
              (liftSuccGL' U₁ : Matrix _ _ R) := rfl
      rw [hU_val, ← mulVec_mulVec, liftSuccGL'_mulVec, hU₁, liftTopTwoGL_mulVec_of_tail_zero]
      have h0 : ((U₂ : Matrix (Fin 2) (Fin 2) R) *ᵥ ![v 0, h]) 0 = g := congrFun hU₂ 0
      have h1 : ((U₂ : Matrix (Fin 2) (Fin 2) R) *ᵥ ![v 0, h]) 1 = 0 := congrFun hU₂ 1
      rw [h0, h1]
      ext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp
      · refine Fin.cases rfl (fun i'' ↦ by simp) i'

/-- **Unimodular Column Compression over a Principal Ideal Domain.** For `1 ≤ m` and any column
vector `v : Fin m → R` over a PID `R`, there exist `g : R` and `U : GL (Fin m) R` such that
`Ideal.span {g} = Ideal.span (Set.range v)` and `U *ᵥ v = Pi.single ⟨0, hm⟩ g`. -/
theorem exists_gl_mulVec_eq_single_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m : ℕ} (hm : 1 ≤ m) (v : Fin m → R) :
    ∃ (g : R) (U : GL (Fin m) R),
      Ideal.span {g} = Ideal.span (Set.range v) ∧
      (U : Matrix (Fin m) (Fin m) R) *ᵥ v = (Pi.single (⟨0, hm⟩ : Fin m) g : Fin m → R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  exact exists_gl_mulVec_fin_succ k v

/-- **Unimodular Row Compression over a Principal Ideal Domain.** For `1 ≤ m` and any row vector
`w : Fin m → R` over a PID `R`, there exist `g : R` and `V : GL (Fin m) R` such that
`Ideal.span {g} = Ideal.span (Set.range w)` and
`w ᵥ* ((V⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = Pi.single ⟨0, hm⟩ g`. -/
theorem exists_mulVec_gl_inv_eq_single_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m : ℕ} (hm : 1 ≤ m) (w : Fin m → R) :
    ∃ (g : R) (V : GL (Fin m) R),
      Ideal.span {g} = Ideal.span (Set.range w) ∧
      w ᵥ* ((V⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) =
        (Pi.single (⟨0, hm⟩ : Fin m) g : Fin m → R) := by
  obtain ⟨g, U, hg, hU⟩ := exists_gl_mulVec_eq_single_zero hm w
  let Ut : GL (Fin m) R :=
    { val := (U : Matrix (Fin m) (Fin m) R)ᵀ
      inv := ((U⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)ᵀ
      val_inv := by rw [← transpose_mul, Units.inv_mul, transpose_one]
      inv_val := by rw [← transpose_mul, Units.mul_inv, transpose_one] }
  refine ⟨g, Ut⁻¹, hg, ?_⟩
  rw [inv_inv, ← mulVec_transpose]
  exact hU

/-- **Unimodular Column-Zero Compression under Conjugation.** For `1 ≤ m` and any matrix
`M : Matrix (Fin (m + 1)) (Fin (m + 1)) R` over a PID `R`, there exist `g : R` and
`G : GL (Fin (m + 1)) R` such that
`Ideal.span {g} = Ideal.span (Set.range fun i : Fin m ↦ M i.succ 0)` and conjugating `M` by `G`
preserves `M 0 0` while compressing the off-diagonal entries of column `0` into
`Pi.single ⟨0, hm⟩ g`. -/
theorem exists_gl_conj_colZero_eq_single_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    ∃ (g : R) (G : GL (Fin (m + 1)) R),
      Ideal.span {g} = Ideal.span (Set.range fun i : Fin m ↦ M i.succ 0) ∧
      ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
        ((G⁻¹ : GL (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) 0 0 = M 0 0 ∧
      ∀ i : Fin m,
        ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * M *
          ((G⁻¹ : GL (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) i.succ 0 =
          (Pi.single (⟨0, hm⟩ : Fin m) g : Fin m → R) i := by
  obtain ⟨g, U, hg_span, hU⟩ :=
    exists_gl_mulVec_eq_single_zero hm (fun i : Fin m ↦ M i.succ 0)
  let G : GL (Fin (m + 1)) R := liftSuccGL' U
  have hcol := liftSuccGL'_conj_colZero U M
  rw [hU] at hcol
  refine ⟨g, G, hg_span, congrFun hcol 0, fun i ↦ congrFun hcol i.succ⟩

end UnimodularCompression

end PaperLib.Matrix
