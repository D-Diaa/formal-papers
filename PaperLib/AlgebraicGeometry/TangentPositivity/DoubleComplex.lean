module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PaperLib.AlgebraicGeometry.TangentPositivity.BoundedComplex

/-!
# Bounded Double Complexes and Total Complex Theorems

This module develops first-quadrant bounded double complexes of `R`-modules, their total complex,
quasi-isomorphisms induced by columnwise quasi-isomorphisms, and the row-cohomology dimension
bound over a field (replacing the first-quadrant spectral sequence in Deligne–Illusie Cartier
splitting).

## Main definitions

- `AlgebraicGeometry.BoundedDoubleComplex`: a first-quadrant bounded double complex of `R`-modules
  with commuting differentials `dh`, `dv`, vanishing for `p ≥ P` or `q ≥ Q`, together with its
  total complex `BoundedDoubleComplex.tot`.

## Main results

- `AlgebraicGeometry.BoundedDoubleComplex.isQuasiIso_totMap_of_col`: a morphism of bounded double
  complexes that is a quasi-isomorphism on every column induces a quasi-isomorphism on total
  complexes.
- `AlgebraicGeometry.BoundedDoubleComplex.finrank_tot_le_sum_row`: for a bounded double complex
  over a field `k` with finite-dimensional row cohomologies,
  `dim_k H^m(Tot D) ≤ ∑_{q ≤ m} dim_k H^{m - q}(D^{•, q})`.
-/

public section

universe u

namespace AlgebraicGeometry

/-! ### Bounded Double Complexes and Total Complex Theorems -/

/-- A first-quadrant bounded double complex of `R`-modules with commuting differentials `dh`, `dv`,
vanishing for `p ≥ P` or `q ≥ Q`. -/
structure BoundedDoubleComplex (R : Type u) [CommRing R] (P Q : ℕ) where
  /-- The underlying bigraded family of `R`-modules. -/
  obj : ℕ → ℕ → Type u
  /-- Additive group structure on each bidegree. -/
  addCommGroup : ∀ p q, AddCommGroup (obj p q)
  /-- `R`-module structure on each bidegree. -/
  module : ∀ p q, Module R (obj p q)
  /-- Horizontal differential `dh : D^{p, q} → D^{p + 1, q}`. -/
  dh : ∀ p q, obj p q →ₗ[R] obj (p + 1) q
  /-- Vertical differential `dv : D^{p, q} → D^{p, q + 1}`. -/
  dv : ∀ p q, obj p q →ₗ[R] obj p (q + 1)
  /-- Horizontal differential squares to zero. -/
  dh_comp_dh : ∀ p q (x : obj p q), dh (p + 1) q (dh p q x) = 0
  /-- Vertical differential squares to zero. -/
  dv_comp_dv : ∀ p q (x : obj p q), dv p (q + 1) (dv p q x) = 0
  /-- Horizontal and vertical differentials commute. -/
  dh_dv : ∀ p q (x : obj p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)
  /-- Vanishing in horizontal degrees `≥ P`. -/
  vanish_h : ∀ p q, P ≤ p → Subsingleton (obj p q)
  /-- Vanishing in vertical degrees `≥ Q`. -/
  vanish_v : ∀ p q, Q ≤ q → Subsingleton (obj p q)

attribute [instance] BoundedDoubleComplex.addCommGroup BoundedDoubleComplex.module

namespace BoundedDoubleComplex

variable {R : Type u} [CommRing R]

/-- Index type for total degree `m`: pairs `(p, q)` with `p + q = m`. -/
abbrev TotIdx (m : ℕ) : Type :=
  { pq : Fin (m + 1) × Fin (m + 1) // pq.1.1 + pq.2.1 = m }

/-- Construct an index in `TotIdx m` from `p, q : ℕ` satisfying `p + q = m`. -/
abbrev totIdx {m : ℕ} (p q : ℕ) (h : p + q = m) : TotIdx m :=
  ⟨(⟨p, Nat.lt_succ_of_le (h ▸ Nat.le_add_right p q)⟩,
    ⟨q, Nat.lt_succ_of_le (h ▸ Nat.le_add_left q p)⟩), h⟩

private lemma tot_funext {m : ℕ} {α : TotIdx m → Type*} {f g : ∀ pq, α pq}
    (h : ∀ (p q : ℕ) (hpq : p + q = m), f (totIdx p q hpq) = g (totIdx p q hpq)) : f = g := by
  funext ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩
  exact h p q hpq

/-- The `p`-th column of a bounded double complex as a bounded cochain complex. -/
@[expose]
def colComplex {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (p : ℕ) : BoundedComplex R Q where
  obj q := D.obj p q
  addCommGroup q := D.addCommGroup p q
  module q := D.module p q
  d q := D.dv p q
  d_comp_d q x := D.dv_comp_dv p q x
  vanish q hq := D.vanish_v p q hq

@[simp]
lemma colComplex_d {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (p q : ℕ) :
    (D.colComplex p).d q = D.dv p q := rfl

/-- The `q`-th row of a bounded double complex as a bounded cochain complex. -/
@[expose]
def rowComplex {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (q : ℕ) : BoundedComplex R P where
  obj p := D.obj p q
  addCommGroup p := D.addCommGroup p q
  module p := D.module p q
  d p := D.dh p q
  d_comp_d p x := D.dh_comp_dh p q x
  vanish p hp := D.vanish_h p q hp

@[simp]
lemma rowComplex_d {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (q p : ℕ) :
    (D.rowComplex q).d p = D.dh p q := rfl

/-- The horizontal contribution to `(tot D).d m` at index `pq = (p, q)`. -/
private def totDiffH {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) :
    ∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 pq.1.2.1
  | ⟨(⟨0, _⟩, ⟨_, _⟩), _⟩ => 0
  | ⟨(⟨p' + 1, _⟩, ⟨q, _⟩), hpq⟩ =>
      D.dh p' q (x (totIdx p' q (by dsimp at hpq; omega)))

/-- The signed vertical contribution to `(tot D).d m` at index `pq = (p, q)`. -/
private def totDiffV {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) :
    ∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 pq.1.2.1
  | ⟨(⟨_, _⟩, ⟨0, _⟩), _⟩ => 0
  | ⟨(⟨p, _⟩, ⟨q' + 1, _⟩), hpq⟩ =>
      (-1 : ℤ) ^ p • D.dv p q' (x (totIdx p q' (by dsimp at hpq; omega)))

private lemma totDiffH_zero {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) (q : ℕ) (h : 0 + q = m + 1) :
    totDiffH D m x (totIdx 0 q h) = 0 := rfl

private lemma totDiffH_succ {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) (p' q : ℕ) (h : p' + 1 + q = m + 1) :
    totDiffH D m x (totIdx (p' + 1) q h) =
      D.dh p' q (x (totIdx p' q (by omega))) := rfl

private lemma totDiffV_zero {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) (p : ℕ) (h : p + 0 = m + 1) :
    totDiffV D m x (totIdx p 0 h) = 0 := rfl

private lemma totDiffV_succ {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) (p q' : ℕ) (h : p + (q' + 1) = m + 1) :
    totDiffV D m x (totIdx p (q' + 1) h) =
      (-1 : ℤ) ^ p • D.dv p q' (x (totIdx p q' (by omega))) := rfl

/-- The total differential `d_Tot : Tot^m(D) →ₗ[R] Tot^{m + 1}(D)` (`dh + (-1)^p dv`). -/
def totDiff {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ) :
    (∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1) →ₗ[R]
      (∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 pq.1.2.1) where
  toFun x pq := totDiffH D m x pq + totDiffV D m x pq
  map_add' x y := by
    apply tot_funext
    intro p q hpq
    dsimp only [Pi.add_apply]
    cases p with
    | zero =>
      cases q with
      | zero => rw [totDiffH_zero, totDiffV_zero, totDiffH_zero, totDiffV_zero,
          totDiffH_zero, totDiffV_zero, add_zero, add_zero]
      | succ q' =>
        rw [totDiffH_zero, totDiffH_zero, totDiffH_zero, zero_add, zero_add, zero_add,
          totDiffV_succ, totDiffV_succ, totDiffV_succ, Pi.add_apply, map_add, smul_add]
    | succ p' =>
      cases q with
      | zero =>
        rw [totDiffV_zero, totDiffV_zero, totDiffV_zero, add_zero, add_zero, add_zero,
          totDiffH_succ, totDiffH_succ, totDiffH_succ, Pi.add_apply, map_add]
      | succ q' =>
        rw [totDiffH_succ, totDiffH_succ, totDiffH_succ, totDiffV_succ, totDiffV_succ,
          totDiffV_succ, Pi.add_apply, Pi.add_apply, map_add, map_add, smul_add]
        abel
  map_smul' r x := by
    apply tot_funext
    intro p q hpq
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    cases p with
    | zero =>
      cases q with
      | zero => rw [totDiffH_zero, totDiffV_zero, totDiffH_zero, totDiffV_zero, add_zero, smul_zero]
      | succ q' =>
        rw [totDiffH_zero, totDiffH_zero, zero_add, zero_add, totDiffV_succ, totDiffV_succ,
          Pi.smul_apply, map_smul, smul_comm]
    | succ p' =>
      cases q with
      | zero =>
        rw [totDiffV_zero, totDiffV_zero, add_zero, add_zero, totDiffH_succ, totDiffH_succ,
          Pi.smul_apply, map_smul]
      | succ q' =>
        rw [totDiffH_succ, totDiffH_succ, totDiffV_succ, totDiffV_succ, Pi.smul_apply,
          Pi.smul_apply, map_smul, map_smul, smul_add, smul_comm]

/-- The total complex `Tot(D)` of a bounded double complex `D`. -/
@[expose]
def tot {P Q : ℕ} (D : BoundedDoubleComplex R P Q) : BoundedComplex R (P + Q) where
  obj m := ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d m := totDiff D m
  d_comp_d m x := by
    apply tot_funext
    intro p q hpq
    change totDiffH D (m + 1) (totDiff D m x) (totIdx p q hpq) +
      totDiffV D (m + 1) (totDiff D m x) (totIdx p q hpq) = 0
    cases p with
    | zero =>
      rw [totDiffH_zero, zero_add]
      cases q with
      | zero => omega
      | succ q' =>
        rw [totDiffV_succ]
        have h1 : 0 + q' = m + 1 := by omega
        change (-1 : ℤ) ^ 0 • D.dv 0 q'
          (totDiffH D m x (totIdx 0 q' h1) + totDiffV D m x (totIdx 0 q' h1)) = 0
        rw [totDiffH_zero, zero_add]
        cases q' with
        | zero => rw [totDiffV_zero, map_zero, smul_zero]
        | succ q'' =>
          rw [totDiffV_succ, map_zsmul, D.dv_comp_dv, smul_zero, smul_zero]
    | succ p' =>
      rw [totDiffH_succ]
      cases q with
      | zero =>
        rw [totDiffV_zero, add_zero]
        have h1 : p' + 0 = m + 1 := by omega
        change D.dh p' 0
          (totDiffH D m x (totIdx p' 0 h1) + totDiffV D m x (totIdx p' 0 h1)) = 0
        rw [totDiffV_zero, add_zero]
        cases p' with
        | zero => rw [totDiffH_zero, map_zero]
        | succ p'' => rw [totDiffH_succ, D.dh_comp_dh]
      | succ q' =>
        rw [totDiffV_succ]
        have h1 : p' + (q' + 1) = m + 1 := by omega
        have h2 : (p' + 1) + q' = m + 1 := by omega
        change D.dh p' (q' + 1)
            (totDiffH D m x (totIdx p' (q' + 1) h1) +
              totDiffV D m x (totIdx p' (q' + 1) h1)) +
          (-1 : ℤ) ^ (p' + 1) • D.dv (p' + 1) q'
            (totDiffH D m x (totIdx (p' + 1) q' h2) +
              totDiffV D m x (totIdx (p' + 1) q' h2)) = 0
        rw [map_add, map_add, smul_add]
        have hHH : D.dh p' (q' + 1)
            (totDiffH D m x (totIdx p' (q' + 1) h1)) = 0 := by
          cases p' with
          | zero => rw [totDiffH_zero, map_zero]
          | succ p'' => rw [totDiffH_succ, D.dh_comp_dh]
        have hVV : (-1 : ℤ) ^ (p' + 1) • D.dv (p' + 1) q'
            (totDiffV D m x (totIdx (p' + 1) q' h2)) = 0 := by
          cases q' with
          | zero => rw [totDiffV_zero, map_zero, smul_zero]
          | succ q'' => rw [totDiffV_succ, map_zsmul, D.dv_comp_dv, smul_zero, smul_zero]
        rw [hHH, zero_add, hVV, add_zero, totDiffV_succ, totDiffH_succ, map_zsmul, D.dh_dv,
          pow_succ', neg_one_mul, neg_zsmul, add_neg_cancel]
  vanish m hm := by
    have _ : ∀ pq : TotIdx m, Subsingleton (D.obj pq.1.1.1 pq.1.2.1) :=
      fun ⟨⟨⟨p, _⟩, ⟨q, _⟩⟩, hpq⟩ ↦ by
        dsimp only at hpq
        by_cases hP : P ≤ p
        · exact D.vanish_h p q hP
        · exact D.vanish_v p q (by omega)
    exact inferInstance

/-- A morphism of bounded double complexes over `R`. -/
structure Hom {P₁ Q₁ P₂ Q₂ : ℕ} (D₁ : BoundedDoubleComplex R P₁ Q₁)
    (D₂ : BoundedDoubleComplex R P₂ Q₂) where
  /-- Component linear maps in each bidegree. -/
  f : ∀ p q, D₁.obj p q →ₗ[R] D₂.obj p q
  /-- Commutativity with horizontal differentials. -/
  comm_h : ∀ p q (x : D₁.obj p q), D₂.dh p q (f p q x) = f (p + 1) q (D₁.dh p q x)
  /-- Commutativity with vertical differentials. -/
  comm_v : ∀ p q (x : D₁.obj p q), D₂.dv p q (f p q x) = f p (q + 1) (D₁.dv p q x)

/-- Induced morphism on the `p`-th column complex. -/
def Hom.colMap {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (φ : Hom D₁ D₂) (p : ℕ) :
    BoundedComplex.Hom (D₁.colComplex p) (D₂.colComplex p) where
  f q := φ.f p q
  comm q x := φ.comm_v p q x

/-- Induced morphism on the total complex. -/
@[expose]
def Hom.totMap {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (φ : Hom D₁ D₂) :
    BoundedComplex.Hom D₁.tot D₂.tot where
  f m :=
    { toFun := fun x pq ↦ φ.f pq.1.1.1 pq.1.2.1 (x pq)
      map_add' := fun (x y : ∀ pq : TotIdx m, D₁.obj pq.1.1.1 pq.1.2.1) ↦ by
        funext pq
        exact map_add (φ.f pq.1.1.1 pq.1.2.1) (x pq) (y pq)
      map_smul' := fun r (x : ∀ pq : TotIdx m, D₁.obj pq.1.1.1 pq.1.2.1) ↦ by
        funext pq
        exact map_smul (φ.f pq.1.1.1 pq.1.2.1) r (x pq) }
  comm m x := by
    apply tot_funext
    intro p q hpq
    let x' : ∀ pq : TotIdx m, D₁.obj pq.1.1.1 pq.1.2.1 := x
    let y : ∀ pq : TotIdx m, D₂.obj pq.1.1.1 pq.1.2.1 :=
      fun pq ↦ φ.f pq.1.1.1 pq.1.2.1 (x' pq)
    change totDiffH D₂ m y (totIdx p q hpq) + totDiffV D₂ m y (totIdx p q hpq) =
      φ.f p q (totDiffH D₁ m x' (totIdx p q hpq) + totDiffV D₁ m x' (totIdx p q hpq))
    rw [map_add]
    congr 1
    · cases p with
      | zero => rw [totDiffH_zero, totDiffH_zero, map_zero]
      | succ p' =>
        rw [totDiffH_succ, totDiffH_succ]
        exact φ.comm_h p' q _
    · cases q with
      | zero => rw [totDiffV_zero, totDiffV_zero, map_zero]
      | succ q' =>
        rw [totDiffV_succ, totDiffV_succ, map_zsmul]
        congr 1
        exact φ.comm_v p q' _

@[simp]
lemma Hom.totMap_f {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (φ : Hom D₁ D₂) (m : ℕ)
    (x : D₁.tot.obj m) (pq : TotIdx m) :
    φ.totMap.f m x pq = φ.f pq.1.1.1 pq.1.2.1 (x pq) := rfl

/-- Horizontal truncation removing column `0` (negating `dv` so `tot` embeds cleanly). -/
def shiftH {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) : BoundedDoubleComplex R P Q where
  obj p q := D.obj (p + 1) q
  addCommGroup p q := D.addCommGroup (p + 1) q
  module p q := D.module (p + 1) q
  dh p q := D.dh (p + 1) q
  dv p q := -D.dv (p + 1) q
  dh_comp_dh p q x := D.dh_comp_dh (p + 1) q x
  dv_comp_dv p q x := by simp [D.dv_comp_dv]
  dh_dv p q x := by simp [D.dh_dv]
  vanish_h p q hp := D.vanish_h (p + 1) q (by omega)
  vanish_v p q hq := D.vanish_v (p + 1) q hq

/-- Vertical truncation removing row `0`. -/
def shiftV {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) : BoundedDoubleComplex R P Q where
  obj p q := D.obj p (q + 1)
  addCommGroup p q := D.addCommGroup p (q + 1)
  module p q := D.module p (q + 1)
  dh p q := D.dh p (q + 1)
  dv p q := D.dv p (q + 1)
  dh_comp_dh p q x := D.dh_comp_dh p (q + 1) x
  dv_comp_dv p q x := D.dv_comp_dv p (q + 1) x
  dh_dv p q x := D.dh_dv p (q + 1) x
  vanish_h p q hp := D.vanish_h p (q + 1) hp
  vanish_v p q hq := D.vanish_v p (q + 1) (by omega)

/-- Induced morphism on `shiftH`. -/
def Hom.shiftH {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R (P₁ + 1) Q₁}
    {D₂ : BoundedDoubleComplex R (P₂ + 1) Q₂} (φ : Hom D₁ D₂) :
    Hom D₁.shiftH D₂.shiftH where
  f p q := φ.f (p + 1) q
  comm_h p q x := φ.comm_h (p + 1) q x
  comm_v p q x := by
    let x' : D₁.obj (p + 1) q := x
    change -D₂.dv (p + 1) q (φ.f (p + 1) q x') = φ.f (p + 1) (q + 1) (-D₁.dv (p + 1) q x')
    rw [map_neg, φ.comm_v]

private def shiftHInclFun {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1) :
    ∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 pq.1.2.1
  | ⟨(⟨0, _⟩, ⟨_, _⟩), _⟩ => 0
  | ⟨(⟨p' + 1, _⟩, ⟨q, _⟩), hpq⟩ => x (totIdx p' q (by dsimp at hpq; omega))

private lemma shiftHInclFun_zero {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1) (q : ℕ) (h : 0 + q = m + 1) :
    shiftHInclFun D m x (totIdx 0 q h) = 0 := rfl

private lemma shiftHInclFun_succ {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1) (p' q : ℕ) (h : p' + 1 + q = m + 1) :
    shiftHInclFun D m x (totIdx (p' + 1) q h) = x (totIdx p' q (by omega)) := rfl

/-- Inclusion `(shiftH D).tot.shift1 ⟶ D.tot` (zero in column `0`). -/
def shiftHIncl {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) :
    BoundedComplex.Hom D.shiftH.tot.shift1 D.tot where
  f
    | 0 => 0
    | m + 1 =>
      { toFun := shiftHInclFun D m
        map_add' := fun x y ↦ by
          let x' : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1 := x
          let y' : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1 := y
          apply tot_funext
          intro p q hpq
          change shiftHInclFun D m (x' + y') (totIdx p q hpq) =
            shiftHInclFun D m x' (totIdx p q hpq) + shiftHInclFun D m y' (totIdx p q hpq)
          cases p with
          | zero => rw [shiftHInclFun_zero, shiftHInclFun_zero, shiftHInclFun_zero, add_zero]
          | succ p' => rw [shiftHInclFun_succ, shiftHInclFun_succ, shiftHInclFun_succ, Pi.add_apply]
        map_smul' := fun r x ↦ by
          let x' : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1 := x
          apply tot_funext
          intro p q hpq
          change shiftHInclFun D m (r • x') (totIdx p q hpq) =
            r • shiftHInclFun D m x' (totIdx p q hpq)
          cases p with
          | zero => rw [shiftHInclFun_zero, shiftHInclFun_zero, smul_zero]
          | succ p' => rw [shiftHInclFun_succ, shiftHInclFun_succ, Pi.smul_apply] }
  comm m x := by
    cases m with
    | zero =>
      rw [BoundedComplex.shift1_d_zero]
      simp
    | succ m =>
      let x' : ∀ pq : TotIdx m, D.obj (pq.1.1.1 + 1) pq.1.2.1 := x
      let xs : ∀ pq : TotIdx m, D.shiftH.obj pq.1.1.1 pq.1.2.1 := x
      let dx : ∀ pq : TotIdx (m + 1), D.obj (pq.1.1.1 + 1) pq.1.2.1 := totDiff D.shiftH m xs
      apply tot_funext
      intro p q hpq
      change totDiffH D (m + 1) (shiftHInclFun D m x') (totIdx p q hpq) +
          totDiffV D (m + 1) (shiftHInclFun D m x') (totIdx p q hpq) =
        shiftHInclFun D (m + 1) dx (totIdx p q hpq)
      cases p with
      | zero =>
        rw [totDiffH_zero, zero_add, shiftHInclFun_zero]
        cases q with
        | zero => omega
        | succ q' => rw [totDiffV_succ, shiftHInclFun_zero, map_zero, smul_zero]
      | succ p' =>
        rw [shiftHInclFun_succ]
        cases p' with
        | zero =>
          rw [totDiffH_succ, shiftHInclFun_zero, map_zero, zero_add (M := D.obj 1 q)]
          cases q with
          | zero =>
            rw [totDiffV_zero]
            have h0 : 0 + 0 = m + 1 := by omega
            change 0 = totDiffH D.shiftH m xs (totIdx 0 0 h0) +
              totDiffV D.shiftH m xs (totIdx 0 0 h0)
            rw [totDiffH_zero, totDiffV_zero]
            change (0 : D.obj 1 0) = 0 + 0
            simp
          | succ q' =>
            rw [totDiffV_succ, shiftHInclFun_succ]
            have h1 : 0 + (q' + 1) = m + 1 := by omega
            have h2 : 0 + q' = m := by omega
            change (-1 : ℤ) ^ 1 • D.dv 1 q' (x' (totIdx 0 q' h2)) =
              totDiffH D.shiftH m xs (totIdx 0 (q' + 1) h1) +
                totDiffV D.shiftH m xs (totIdx 0 (q' + 1) h1)
            rw [totDiffH_zero, totDiffV_succ]
            change (-1 : ℤ) ^ 1 • D.dv 1 q' (x' (totIdx 0 q' h2)) =
              0 + (-1 : ℤ) ^ 0 • (-D.dv 1 q') (x' (totIdx 0 q' h2))
            simp
        | succ p'' =>
          rw [totDiffH_succ, shiftHInclFun_succ]
          cases q with
          | zero =>
            rw [totDiffV_zero, add_zero (M := D.obj (p'' + 2) 0)]
            have h1 : (p'' + 1) + 0 = m + 1 := by omega
            have h2 : p'' + 0 = m := by omega
            change D.dh (p'' + 1) 0 (x' (totIdx p'' 0 h2)) =
              totDiffH D.shiftH m xs (totIdx (p'' + 1) 0 h1) +
                totDiffV D.shiftH m xs (totIdx (p'' + 1) 0 h1)
            rw [totDiffH_succ, totDiffV_zero]
            change D.dh (p'' + 1) 0 (x' (totIdx p'' 0 h2)) =
              D.dh (p'' + 1) 0 (x' (totIdx p'' 0 h2)) + 0
            simp
          | succ q' =>
            rw [totDiffV_succ, shiftHInclFun_succ]
            have h1 : (p'' + 1) + (q' + 1) = m + 1 := by omega
            have h2 : p'' + (q' + 1) = m := by omega
            have h3 : (p'' + 1) + q' = m := by omega
            change D.dh (p'' + 1) (q' + 1) (x' (totIdx p'' (q' + 1) h2)) +
                (-1 : ℤ) ^ (p'' + 2) • D.dv (p'' + 2) q' (x' (totIdx (p'' + 1) q' h3)) =
              totDiffH D.shiftH m xs (totIdx (p'' + 1) (q' + 1) h1) +
                totDiffV D.shiftH m xs (totIdx (p'' + 1) (q' + 1) h1)
            rw [totDiffH_succ, totDiffV_succ]
            change D.dh (p'' + 1) (q' + 1) (x' (totIdx p'' (q' + 1) h2)) +
                (-1 : ℤ) ^ (p'' + 2) • D.dv (p'' + 2) q' (x' (totIdx (p'' + 1) q' h3)) =
              D.dh (p'' + 1) (q' + 1) (x' (totIdx p'' (q' + 1) h2)) +
                (-1 : ℤ) ^ (p'' + 1) • (-D.dv (p'' + 2) q') (x' (totIdx (p'' + 1) q' h3))
            rw [LinearMap.neg_apply, smul_neg, pow_succ, mul_neg_one, neg_zsmul]

/-- Projection `D.tot ⟶ D.colComplex 0` (restricting to bidegree `(0, m)`). -/
def colZeroProj {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) :
    BoundedComplex.Hom D.tot (D.colComplex 0) where
  f m :=
    { toFun := fun x ↦ x (totIdx 0 m (by omega))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm m x := by
    let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1 := x
    have h0 : 0 + m = m := Nat.zero_add m
    have h1 : 0 + (m + 1) = m + 1 := Nat.zero_add (m + 1)
    change D.dv 0 m (x' (totIdx 0 m h0)) =
      totDiffH D m x' (totIdx 0 (m + 1) h1) +
        totDiffV D m x' (totIdx 0 (m + 1) h1)
    rw [totDiffH_zero, totDiffV_succ]
    simp

private lemma shiftH_shortExact {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) :
    (∀ m, Function.Injective (D.shiftHIncl.f m)) ∧
    (∀ m, Function.Surjective (D.colZeroProj.f m)) ∧
    (∀ m, Function.Exact (D.shiftHIncl.f m) (D.colZeroProj.f m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x y hxy
    cases m with
    | zero => exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) x y
    | succ m =>
      apply tot_funext
      intro p q hpq
      exact congrFun hxy (totIdx (p + 1) q (by omega))
  · intro m y
    refine ⟨fun pq ↦
      if h : pq.1.1.1 = 0 then
        cast (by have := pq.2; rw [h, show pq.1.2.1 = m by omega]; rfl :
          (D.colComplex 0).obj m = D.obj pq.1.1.1 pq.1.2.1) y
      else 0, ?_⟩
    change (if h : 0 = 0 then cast rfl y else 0) = y
    simp
  · intro m z
    constructor
    · intro hz
      cases m with
      | zero =>
        refine ⟨PUnit.unit, ?_⟩
        apply tot_funext
        intro p q hpq
        have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0
        exact hz.symm
      | succ m =>
        refine ⟨fun ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩ ↦
          z (totIdx (p + 1) q (by dsimp at hpq; omega)), ?_⟩
        apply tot_funext
        intro p q hpq
        cases p with
        | zero =>
          have hq' : q = m + 1 := by omega
          subst hq'
          exact hz.symm
        | succ p' => rfl
    · rintro ⟨x, rfl⟩
      cases m with
      | zero => rfl
      | succ m => rfl

private lemma boundedHom_ext {N₁ N₂ : ℕ} {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    {φ ψ : BoundedComplex.Hom C₁ C₂} (h : ∀ q x, φ.f q x = ψ.f q x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext q
  exact LinearMap.ext (h q)

private def shiftHColEquiv {P Q : ℕ} (D : BoundedDoubleComplex R (P + 1) Q) (p q : ℕ) :
    (D.shiftH.colComplex p).cohom q ≃ₗ[R] (D.colComplex (p + 1)).cohom q :=
  let toQ : LinearMap.ker ((D.shiftH.colComplex p).d q) →ₗ[R] (D.colComplex (p + 1)).cohom q :=
    { toFun := fun ⟨x, hx⟩ ↦
        Submodule.Quotient.mk ⟨x, by
          let x' : D.obj (p + 1) q := x
          change D.dv (p + 1) q x' = 0
          have hx' : (-D.dv (p + 1) q) x' = 0 := hx
          rw [LinearMap.neg_apply, neg_eq_zero] at hx'
          exact hx'⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fromQ : LinearMap.ker ((D.colComplex (p + 1)).d q) →ₗ[R]
      (D.shiftH.colComplex p).cohom q :=
    { toFun := fun ⟨x, hx⟩ ↦
        Submodule.Quotient.mk ⟨x, by
          let x' : D.obj (p + 1) q := x
          change (-D.dv (p + 1) q) x' = 0
          have hx' : D.dv (p + 1) q x' = 0 := hx
          rw [LinearMap.neg_apply, neg_eq_zero]
          exact hx'⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : (D.shiftH.colComplex p).cohom q →ₗ[R] (D.colComplex (p + 1)).cohom q :=
    Submodule.liftQ ((D.shiftH.colComplex p).bdry q) toQ (by
      intro ⟨x, hx⟩ hmem
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨x, _⟩ : LinearMap.ker ((D.colComplex (p + 1)).d q)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases q with
      | zero =>
        rw [BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem ⊢
        exact Subtype.ext (show x = 0 from congrArg Subtype.val hmem)
      | succ q =>
        rw [BoundedComplex.mem_bdry_succ] at hmem ⊢
        obtain ⟨y, hy⟩ := hmem
        refine ⟨-y, ?_⟩
        let x' : D.obj (p + 1) (q + 1) := x
        let y' : D.obj (p + 1) q := y
        change D.dv (p + 1) q (-y') = x'
        have hy' : (-D.dv (p + 1) q) y' = x' := hy
        rw [LinearMap.neg_apply] at hy'
        rw [map_neg]
        exact hy')
  let bwd : (D.colComplex (p + 1)).cohom q →ₗ[R] (D.shiftH.colComplex p).cohom q :=
    Submodule.liftQ ((D.colComplex (p + 1)).bdry q) fromQ (by
      intro ⟨x, hx⟩ hmem
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨x, _⟩ : LinearMap.ker ((D.shiftH.colComplex p).d q)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases q with
      | zero =>
        rw [BoundedComplex.bdry_zero, Submodule.mem_bot] at hmem ⊢
        exact Subtype.ext (show x = 0 from congrArg Subtype.val hmem)
      | succ q =>
        rw [BoundedComplex.mem_bdry_succ] at hmem ⊢
        obtain ⟨y, hy⟩ := hmem
        refine ⟨-y, ?_⟩
        let x' : D.obj (p + 1) (q + 1) := x
        let y' : D.obj (p + 1) q := y
        change (-D.dv (p + 1) q) (-y') = x'
        have hy' : D.dv (p + 1) q y' = x' := hy
        rw [LinearMap.neg_apply, map_neg, neg_neg]
        exact hy')
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rfl)
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rfl)

/-- **Double-complex quasi-isomorphism theorem**: a morphism of bounded double complexes over `R`
that is a quasi-isomorphism on every column induces a quasi-isomorphism on total complexes. -/
theorem isQuasiIso_totMap_of_col :
    ∀ {P Q : ℕ} {D₁ D₂ : BoundedDoubleComplex R P Q} (φ : Hom D₁ D₂),
      (∀ p, BoundedComplex.IsQuasiIso (φ.colMap p)) → BoundedComplex.IsQuasiIso φ.totMap := by
  intro P
  induction P with
  | zero =>
    intro Q D₁ D₂ φ _ m
    have _ : ∀ pq : TotIdx m, Subsingleton (D₁.obj pq.1.1.1 pq.1.2.1) :=
      fun pq ↦ D₁.vanish_h pq.1.1.1 pq.1.2.1 (Nat.zero_le _)
    have _ : ∀ pq : TotIdx m, Subsingleton (D₂.obj pq.1.1.1 pq.1.2.1) :=
      fun pq ↦ D₂.vanish_h pq.1.1.1 pq.1.2.1 (Nat.zero_le _)
    have _ : Subsingleton (D₁.tot.obj m) :=
      inferInstanceAs (Subsingleton (∀ pq : TotIdx m, D₁.obj pq.1.1.1 pq.1.2.1))
    have _ : Subsingleton (D₂.tot.obj m) :=
      inferInstanceAs (Subsingleton (∀ pq : TotIdx m, D₂.obj pq.1.1.1 pq.1.2.1))
    have _ : Subsingleton (D₁.tot.cohom m) := inferInstance
    have _ : Subsingleton (D₂.tot.cohom m) := inferInstance
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ P ih =>
    intro Q D₁ D₂ φ hcol
    have hshift_qiso : BoundedComplex.IsQuasiIso φ.shiftH.totMap.shift1 := by
      rw [BoundedComplex.isQuasiIso_shift1_iff]
      refine ih φ.shiftH fun p q ↦ ?_
      have hcomm (x : (D₁.shiftH.colComplex p).cohom q) :
          shiftHColEquiv D₂ p q (BoundedComplex.cohomMap (φ.shiftH.colMap p) q x) =
            BoundedComplex.cohomMap (φ.colMap (p + 1)) q (shiftHColEquiv D₁ p q x) := by
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl
      have heq : BoundedComplex.cohomMap (φ.shiftH.colMap p) q =
          (shiftHColEquiv D₂ p q).symm.toLinearMap.comp
            ((BoundedComplex.cohomMap (φ.colMap (p + 1)) q).comp
              (shiftHColEquiv D₁ p q).toLinearMap) := by
        apply LinearMap.ext
        intro x
        apply (shiftHColEquiv D₂ p q).injective
        rw [hcomm]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      rw [heq]
      exact (shiftHColEquiv D₂ p q).symm.bijective.comp
        ((hcol (p + 1) q).comp (shiftHColEquiv D₁ p q).bijective)
    obtain ⟨hf₁, hg₁, hex₁⟩ := shiftH_shortExact D₁
    obtain ⟨hf₂, hg₂, hex₂⟩ := shiftH_shortExact D₂
    have hsq1 : ∀ m x, φ.totMap.f m (D₁.shiftHIncl.f m x) =
        D₂.shiftHIncl.f m (φ.shiftH.totMap.shift1.f m x) := by
      intro m x
      cases m with
      | zero => simp [shiftHIncl]
      | succ m =>
        let x' : ∀ pq : TotIdx m, D₁.obj (pq.1.1.1 + 1) pq.1.2.1 := x
        let y' : ∀ pq : TotIdx m, D₂.obj (pq.1.1.1 + 1) pq.1.2.1 := φ.shiftH.totMap.f m x
        apply tot_funext
        intro p q hpq
        change φ.f p q (shiftHInclFun D₁ m x' (totIdx p q hpq)) =
          shiftHInclFun D₂ m y' (totIdx p q hpq)
        cases p with
        | zero => rw [shiftHInclFun_zero, shiftHInclFun_zero, map_zero]
        | succ p' => rw [shiftHInclFun_succ, shiftHInclFun_succ]; rfl
    have hsq2 : ∀ m x, (φ.colMap 0).f m (D₁.colZeroProj.f m x) =
        D₂.colZeroProj.f m (φ.totMap.f m x) := fun _ _ ↦ rfl
    have hcomp1 : φ.totMap.comp D₁.shiftHIncl = D₂.shiftHIncl.comp φ.shiftH.totMap.shift1 :=
      boundedHom_ext hsq1
    have hcomp2 : (φ.colMap 0).comp D₁.colZeroProj = D₂.colZeroProj.comp φ.totMap :=
      boundedHom_ext hsq2
    intro m
    cases m with
    | zero =>
      have _ : Subsingleton (D₁.shiftH.tot.shift1.cohom 0) :=
        BoundedComplex.subsingleton_cohom_shift1_zero _
      have _ : Subsingleton (D₂.shiftH.tot.shift1.cohom 0) :=
        BoundedComplex.subsingleton_cohom_shift1_zero _
      exact BoundedComplex.five_lemma
        (a₁ := (0 : PUnit →ₗ[R] D₁.shiftH.tot.shift1.cohom 0))
        (a₂ := BoundedComplex.cohomMap D₁.shiftHIncl 0)
        (a₃ := BoundedComplex.cohomMap D₁.colZeroProj 0)
        (a₄ := BoundedComplex.connectHom hf₁ hg₁ hex₁ 0)
        (b₁ := (0 : PUnit →ₗ[R] D₂.shiftH.tot.shift1.cohom 0))
        (b₂ := BoundedComplex.cohomMap D₂.shiftHIncl 0)
        (b₃ := BoundedComplex.cohomMap D₂.colZeroProj 0)
        (b₄ := BoundedComplex.connectHom hf₂ hg₂ hex₂ 0)
        (f₁ := LinearMap.id)
        (f₂ := BoundedComplex.cohomMap φ.shiftH.totMap.shift1 0)
        (f₃ := BoundedComplex.cohomMap φ.totMap 0)
        (f₄ := BoundedComplex.cohomMap (φ.colMap 0) 0)
        (f₅ := BoundedComplex.cohomMap φ.shiftH.totMap.shift1 1)
        (fun _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩,
          fun ⟨_, hx⟩ ↦ by rw [← hx, LinearMap.zero_apply, map_zero]⟩)
        (BoundedComplex.exact_cohomMap_cohomMap hf₁ hg₁ hex₁ 0)
        (BoundedComplex.exact_cohomMap_connectHom hf₁ hg₁ hex₁ 0)
        (fun _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩,
          fun ⟨_, hx⟩ ↦ by rw [← hx, LinearMap.zero_apply, map_zero]⟩)
        (BoundedComplex.exact_cohomMap_cohomMap hf₂ hg₂ hex₂ 0)
        (BoundedComplex.exact_cohomMap_connectHom hf₂ hg₂ hex₂ 0)
        (fun _ ↦ Subsingleton.elim _ _)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ 0) hcomp1) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ 0) hcomp2) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            φ.shiftH.totMap.shift1 φ.totMap (φ.colMap 0) hsq1 hsq2 0) x)
        (fun y ↦ ⟨y, rfl⟩) (hshift_qiso 0) (hcol 0 0) (hshift_qiso 1).1
    | succ m =>
      exact BoundedComplex.five_lemma
        (a₁ := BoundedComplex.connectHom hf₁ hg₁ hex₁ m)
        (a₂ := BoundedComplex.cohomMap D₁.shiftHIncl (m + 1))
        (a₃ := BoundedComplex.cohomMap D₁.colZeroProj (m + 1))
        (a₄ := BoundedComplex.connectHom hf₁ hg₁ hex₁ (m + 1))
        (b₁ := BoundedComplex.connectHom hf₂ hg₂ hex₂ m)
        (b₂ := BoundedComplex.cohomMap D₂.shiftHIncl (m + 1))
        (b₃ := BoundedComplex.cohomMap D₂.colZeroProj (m + 1))
        (b₄ := BoundedComplex.connectHom hf₂ hg₂ hex₂ (m + 1))
        (f₁ := BoundedComplex.cohomMap (φ.colMap 0) m)
        (f₂ := BoundedComplex.cohomMap φ.shiftH.totMap.shift1 (m + 1))
        (f₃ := BoundedComplex.cohomMap φ.totMap (m + 1))
        (f₄ := BoundedComplex.cohomMap (φ.colMap 0) (m + 1))
        (f₅ := BoundedComplex.cohomMap φ.shiftH.totMap.shift1 (m + 2))
        (BoundedComplex.exact_connectHom_cohomMap hf₁ hg₁ hex₁ m)
        (BoundedComplex.exact_cohomMap_cohomMap hf₁ hg₁ hex₁ (m + 1))
        (BoundedComplex.exact_cohomMap_connectHom hf₁ hg₁ hex₁ (m + 1))
        (BoundedComplex.exact_connectHom_cohomMap hf₂ hg₂ hex₂ m)
        (BoundedComplex.exact_cohomMap_cohomMap hf₂ hg₂ hex₂ (m + 1))
        (BoundedComplex.exact_cohomMap_connectHom hf₂ hg₂ hex₂ (m + 1))
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            φ.shiftH.totMap.shift1 φ.totMap (φ.colMap 0) hsq1 hsq2 m) x)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ (m + 1)) hcomp1) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ (m + 1)) hcomp2) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            φ.shiftH.totMap.shift1 φ.totMap (φ.colMap 0) hsq1 hsq2 (m + 1)) x)
        (hcol 0 m).2 (hshift_qiso (m + 1)) (hcol 0 (m + 1)) (hshift_qiso (m + 2)).1

private def shiftVInclFun {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1)) :
    ∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 pq.1.2.1
  | ⟨(⟨_, _⟩, ⟨0, _⟩), _⟩ => 0
  | ⟨(⟨p, _⟩, ⟨q' + 1, _⟩), hpq⟩ => x (totIdx p q' (by dsimp at hpq; omega))

private lemma shiftVInclFun_zero {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1)) (p : ℕ) (h : p + 0 = m + 1) :
    shiftVInclFun D m x (totIdx p 0 h) = 0 := rfl

private lemma shiftVInclFun_succ {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) (m : ℕ)
    (x : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1)) (p q' : ℕ) (h : p + (q' + 1) = m + 1) :
    shiftVInclFun D m x (totIdx p (q' + 1) h) = x (totIdx p q' (by omega)) := rfl

/-- Inclusion `(shiftV D).tot.shift1 ⟶ D.tot` (zero in row `0`). -/
def shiftVIncl {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) :
    BoundedComplex.Hom D.shiftV.tot.shift1 D.tot where
  f
    | 0 => 0
    | m + 1 =>
      { toFun := shiftVInclFun D m
        map_add' := fun x y ↦ by
          let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1) := x
          let y' : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1) := y
          apply tot_funext
          intro p q hpq
          change shiftVInclFun D m (x' + y') (totIdx p q hpq) =
            shiftVInclFun D m x' (totIdx p q hpq) + shiftVInclFun D m y' (totIdx p q hpq)
          cases q with
          | zero => rw [shiftVInclFun_zero, shiftVInclFun_zero, shiftVInclFun_zero, add_zero]
          | succ q' => rw [shiftVInclFun_succ, shiftVInclFun_succ, shiftVInclFun_succ, Pi.add_apply]
        map_smul' := fun r x ↦ by
          let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1) := x
          apply tot_funext
          intro p q hpq
          change shiftVInclFun D m (r • x') (totIdx p q hpq) =
            r • shiftVInclFun D m x' (totIdx p q hpq)
          cases q with
          | zero => rw [shiftVInclFun_zero, shiftVInclFun_zero, smul_zero]
          | succ q' => rw [shiftVInclFun_succ, shiftVInclFun_succ, Pi.smul_apply] }
  comm m x := by
    cases m with
    | zero =>
      rw [BoundedComplex.shift1_d_zero]
      simp
    | succ m =>
      let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 (pq.1.2.1 + 1) := x
      let xs : ∀ pq : TotIdx m, D.shiftV.obj pq.1.1.1 pq.1.2.1 := x
      let dx : ∀ pq : TotIdx (m + 1), D.obj pq.1.1.1 (pq.1.2.1 + 1) := totDiff D.shiftV m xs
      apply tot_funext
      intro p q hpq
      change totDiffH D (m + 1) (shiftVInclFun D m x') (totIdx p q hpq) +
          totDiffV D (m + 1) (shiftVInclFun D m x') (totIdx p q hpq) =
        shiftVInclFun D (m + 1) dx (totIdx p q hpq)
      cases q with
      | zero =>
        rw [totDiffV_zero, add_zero (M := D.obj p 0), shiftVInclFun_zero]
        cases p with
        | zero => omega
        | succ p' => rw [totDiffH_succ, shiftVInclFun_zero, map_zero]
      | succ q' =>
        rw [shiftVInclFun_succ]
        cases q' with
        | zero =>
          rw [totDiffV_succ, shiftVInclFun_zero, map_zero, smul_zero, add_zero (M := D.obj p 1)]
          cases p with
          | zero =>
            rw [totDiffH_zero]
            have h0 : 0 + 0 = m + 1 := by omega
            change 0 = totDiffH D.shiftV m xs (totIdx 0 0 h0) +
              totDiffV D.shiftV m xs (totIdx 0 0 h0)
            rw [totDiffH_zero, totDiffV_zero]
            change (0 : D.obj 0 1) = 0 + 0
            simp
          | succ p' =>
            rw [totDiffH_succ, shiftVInclFun_succ]
            have h1 : (p' + 1) + 0 = m + 1 := by omega
            have h2 : p' + 0 = m := by omega
            change D.dh p' 1 (x' (totIdx p' 0 h2)) =
              totDiffH D.shiftV m xs (totIdx (p' + 1) 0 h1) +
                totDiffV D.shiftV m xs (totIdx (p' + 1) 0 h1)
            rw [totDiffH_succ, totDiffV_zero]
            change D.dh p' 1 (x' (totIdx p' 0 h2)) =
              D.dh p' 1 (x' (totIdx p' 0 h2)) + 0
            simp
        | succ q'' =>
          rw [totDiffV_succ, shiftVInclFun_succ]
          cases p with
          | zero =>
            rw [totDiffH_zero, zero_add (M := D.obj 0 (q'' + 2))]
            have h1 : 0 + (q'' + 1) = m + 1 := by omega
            have h2 : 0 + q'' = m := by omega
            change (-1 : ℤ) ^ 0 • D.dv 0 (q'' + 1) (x' (totIdx 0 q'' h2)) =
              totDiffH D.shiftV m xs (totIdx 0 (q'' + 1) h1) +
                totDiffV D.shiftV m xs (totIdx 0 (q'' + 1) h1)
            rw [totDiffH_zero, totDiffV_succ]
            change (-1 : ℤ) ^ 0 • D.dv 0 (q'' + 1) (x' (totIdx 0 q'' h2)) =
              0 + (-1 : ℤ) ^ 0 • D.dv 0 (q'' + 1) (x' (totIdx 0 q'' h2))
            simp
          | succ p' =>
            rw [totDiffH_succ, shiftVInclFun_succ]
            have h1 : (p' + 1) + (q'' + 1) = m + 1 := by omega
            have h2 : p' + (q'' + 1) = m := by omega
            have h3 : (p' + 1) + q'' = m := by omega
            change D.dh p' (q'' + 2) (x' (totIdx p' (q'' + 1) h2)) +
                (-1 : ℤ) ^ (p' + 1) •
                  D.dv (p' + 1) (q'' + 1) (x' (totIdx (p' + 1) q'' h3)) =
              totDiffH D.shiftV m xs (totIdx (p' + 1) (q'' + 1) h1) +
                totDiffV D.shiftV m xs (totIdx (p' + 1) (q'' + 1) h1)
            rw [totDiffH_succ, totDiffV_succ]
            rfl

/-- Projection `D.tot ⟶ D.rowComplex 0` (restricting to bidegree `(m, 0)`). -/
def rowZeroProj {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) :
    BoundedComplex.Hom D.tot (D.rowComplex 0) where
  f m :=
    { toFun := fun x ↦ x (totIdx m 0 (by omega))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm m x := by
    let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1 := x
    have h0 : m + 0 = m := Nat.add_zero m
    have h1 : (m + 1) + 0 = m + 1 := Nat.add_zero (m + 1)
    change D.dh m 0 (x' (totIdx m 0 h0)) =
      totDiffH D m x' (totIdx (m + 1) 0 h1) +
        totDiffV D m x' (totIdx (m + 1) 0 h1)
    rw [totDiffV_zero, totDiffH_succ]
    simp

private lemma shiftV_shortExact {P Q : ℕ} (D : BoundedDoubleComplex R P (Q + 1)) :
    (∀ m, Function.Injective (D.shiftVIncl.f m)) ∧
    (∀ m, Function.Surjective (D.rowZeroProj.f m)) ∧
    (∀ m, Function.Exact (D.shiftVIncl.f m) (D.rowZeroProj.f m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x y hxy
    cases m with
    | zero => exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) x y
    | succ m =>
      apply tot_funext
      intro p q hpq
      exact congrFun hxy (totIdx p (q + 1) (by omega))
  · intro m y
    refine ⟨fun pq ↦
      if h : pq.1.2.1 = 0 then
        cast (by have := pq.2; rw [h, show pq.1.1.1 = m by omega]; rfl :
          (D.rowComplex 0).obj m = D.obj pq.1.1.1 pq.1.2.1) y
      else 0, ?_⟩
    change (if h : 0 = 0 then cast rfl y else 0) = y
    simp
  · intro m z
    constructor
    · intro hz
      cases m with
      | zero =>
        refine ⟨PUnit.unit, ?_⟩
        apply tot_funext
        intro p q hpq
        have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0
        exact hz.symm
      | succ m =>
        refine ⟨fun ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩ ↦
          z (totIdx p (q + 1) (by dsimp at hpq; omega)), ?_⟩
        apply tot_funext
        intro p q hpq
        cases q with
        | zero =>
          have hp' : p = m + 1 := by omega
          subst hp'
          exact hz.symm
        | succ q' => rfl
    · rintro ⟨x, rfl⟩
      cases m with
      | zero => rfl
      | succ m => rfl

/-- **Dimension bound for total cohomology of a bounded double complex over a field**:
`dim_k H^m(Tot D) ≤ ∑_{q ≤ m} dim_k H^{m - q}(D^{•, q})`. -/
theorem finrank_tot_le_sum_row {k : Type u} [Field k] :
    ∀ {P Q : ℕ} (D : BoundedDoubleComplex k P Q),
      (∀ q p, FiniteDimensional k ((D.rowComplex q).cohom p)) →
      ∀ m, FiniteDimensional k (D.tot.cohom m) ∧
        Module.finrank k (D.tot.cohom m) ≤
          ∑ q ∈ Finset.range (m + 1), Module.finrank k ((D.rowComplex q).cohom (m - q)) := by
  intro P Q
  induction Q with
  | zero =>
    intro D _ m
    have _ : ∀ pq : TotIdx m, Subsingleton (D.obj pq.1.1.1 pq.1.2.1) :=
      fun pq ↦ D.vanish_v pq.1.1.1 pq.1.2.1 (Nat.zero_le _)
    have _ : Subsingleton (D.tot.obj m) :=
      inferInstanceAs (Subsingleton (∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1))
    have _ : Subsingleton (D.tot.cohom m) := inferInstance
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_eq_zero_of_subsingleton]
    exact Nat.zero_le _
  | succ Q ih =>
    intro D hfin m
    obtain ⟨hf, hg, hex⟩ := shiftV_shortExact D
    have hfin_shift : ∀ q p, FiniteDimensional k ((D.shiftV.rowComplex q).cohom p) :=
      fun q p ↦ hfin (q + 1) p
    have h1_fin : FiniteDimensional k (D.shiftV.tot.shift1.cohom m) := by
      cases m with
      | zero =>
        have _ : Subsingleton (D.shiftV.tot.shift1.cohom 0) :=
          BoundedComplex.subsingleton_cohom_shift1_zero _
        exact inferInstance
      | succ m' =>
        have _ := (ih D.shiftV hfin_shift m').1
        exact LinearEquiv.finiteDimensional (D.shiftV.tot.cohomShift1SuccEquiv m').symm
    have _ : FiniteDimensional k ((D.rowComplex 0).cohom m) := hfin 0 m
    let f1 := BoundedComplex.cohomMap D.shiftVIncl m
    let g1 := BoundedComplex.cohomMap D.rowZeroProj m
    have hex_m := BoundedComplex.exact_cohomMap_cohomMap hf hg hex m
    have hker_eq : LinearMap.ker g1 = LinearMap.range f1 := by
      ext x
      exact hex_m x
    have _ : FiniteDimensional k (LinearMap.range f1) := inferInstance
    have _ : FiniteDimensional k (LinearMap.ker g1) := hker_eq ▸ inferInstance
    have _ : FiniteDimensional k (LinearMap.range g1) := inferInstance
    have _ : FiniteDimensional k (D.tot.cohom m ⧸ LinearMap.ker g1) :=
      LinearEquiv.finiteDimensional g1.quotKerEquivRange.symm
    have hfin_tot : FiniteDimensional k (D.tot.cohom m) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker g1)
    refine ⟨hfin_tot, ?_⟩
    have hadd := LinearMap.finrank_range_add_finrank_ker g1
    have hrange_f1 : Module.finrank k (LinearMap.range f1) ≤
        Module.finrank k (D.shiftV.tot.shift1.cohom m) :=
      LinearMap.finrank_range_le f1
    have hrange_g1 : Module.finrank k (LinearMap.range g1) ≤
        Module.finrank k ((D.rowComplex 0).cohom m) :=
      Submodule.finrank_le (LinearMap.range g1)
    have hstep : Module.finrank k (D.tot.cohom m) ≤
        Module.finrank k ((D.rowComplex 0).cohom m) +
          Module.finrank k (D.shiftV.tot.shift1.cohom m) := by
      rw [hker_eq] at hadd
      omega
    rw [Finset.sum_range_succ' (fun q ↦ Module.finrank k ((D.rowComplex q).cohom (m - q))) m]
    simp only [Nat.sub_zero]
    cases m with
    | zero =>
      have _ : Subsingleton (D.shiftV.tot.shift1.cohom 0) :=
        BoundedComplex.subsingleton_cohom_shift1_zero _
      rw [Module.finrank_eq_zero_of_subsingleton (R := k) (M := D.shiftV.tot.shift1.cohom 0)]
        at hstep
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      omega
    | succ m' =>
      have hih := (ih D.shiftV hfin_shift m').2
      have heq_shift : Module.finrank k (D.shiftV.tot.shift1.cohom (m' + 1)) =
          Module.finrank k (D.shiftV.tot.cohom m') :=
        (D.shiftV.tot.cohomShift1SuccEquiv m').finrank_eq
      have hsum_eq :
          ∑ q ∈ Finset.range (m' + 1),
            Module.finrank k ((D.shiftV.rowComplex q).cohom (m' - q)) =
          ∑ q ∈ Finset.range (m' + 1),
            Module.finrank k ((D.rowComplex (q + 1)).cohom (m' + 1 - (q + 1))) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have : m' + 1 - (q + 1) = m' - q := by omega
        rw [this]
        rfl
      omega

/-! ### Total Differential Evaluation and Lower-Triangular Quasi-Isomorphisms -/

lemma tot_d_apply_zero_succ {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : D.tot.obj m) (q' : ℕ) (h : 0 + (q' + 1) = m + 1) :
    D.tot.d m x (totIdx 0 (q' + 1) h) =
      D.dv 0 q' (x (totIdx 0 q' (by omega))) := by
  let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1 := x
  change totDiffH D m x' (totIdx 0 (q' + 1) h) + totDiffV D m x' (totIdx 0 (q' + 1) h) = _
  rw [totDiffH_zero, zero_add, totDiffV_succ, pow_zero, one_zsmul]

lemma tot_d_apply_succ_zero {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : D.tot.obj m) (p' : ℕ) (h : (p' + 1) + 0 = m + 1) :
    D.tot.d m x (totIdx (p' + 1) 0 h) =
      D.dh p' 0 (x (totIdx p' 0 (by omega))) := by
  let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1 := x
  change totDiffH D m x' (totIdx (p' + 1) 0 h) + totDiffV D m x' (totIdx (p' + 1) 0 h) = _
  rw [totDiffH_succ, totDiffV_zero, add_zero]

lemma tot_d_apply_succ_succ {P Q : ℕ} (D : BoundedDoubleComplex R P Q) (m : ℕ)
    (x : D.tot.obj m) (p' q' : ℕ) (h : (p' + 1) + (q' + 1) = m + 1) :
    D.tot.d m x (totIdx (p' + 1) (q' + 1) h) =
      D.dh p' (q' + 1) (x (totIdx p' (q' + 1) (by omega))) +
        (-1 : ℤ) ^ (p' + 1) • D.dv (p' + 1) q' (x (totIdx (p' + 1) q' (by omega))) := by
  let x' : ∀ pq : TotIdx m, D.obj pq.1.1.1 pq.1.2.1 := x
  change totDiffH D m x' (totIdx (p' + 1) (q' + 1) h) +
      totDiffV D m x' (totIdx (p' + 1) (q' + 1) h) = _
  rw [totDiffH_succ, totDiffV_succ]

/-- Embed an element `z : D.obj r q` into `D.tot.obj m` (for `r + q = m`) at bidegree `(r, q)`
and `0` elsewhere. -/
def singleTot {P Q : ℕ} (D : BoundedDoubleComplex R P Q) {m : ℕ} (r q : ℕ) (hrq : r + q = m) :
    D.obj r q →ₗ[R] D.tot.obj m where
  toFun z pq :=
    if h : pq.1.1.1 = r then
      cast (by have := pq.2; rw [h, show pq.1.2.1 = q by omega] :
        D.obj r q = D.obj pq.1.1.1 pq.1.2.1) z
    else 0
  map_add' z₁ z₂ := by
    apply tot_funext
    intro p q' hpq
    by_cases h : p = r
    · subst h
      have hq' : q' = q := by omega
      subst hq'
      change (if h : p = p then cast rfl (z₁ + z₂) else 0) =
        (if h : p = p then cast rfl z₁ else 0) + (if h : p = p then cast rfl z₂ else 0)
      simp
    · change (if h' : p = r then _ else (0 : D.obj p q')) =
        (if h' : p = r then _ else (0 : D.obj p q')) +
          (if h' : p = r then _ else (0 : D.obj p q'))
      simp [h]
  map_smul' a z := by
    apply tot_funext
    intro p q' hpq
    by_cases h : p = r
    · subst h
      have hq' : q' = q := by omega
      subst hq'
      change (if h : p = p then cast rfl (a • z) else 0) =
        a • (if h : p = p then cast rfl z else 0)
      simp
    · change (if h' : p = r then _ else (0 : D.obj p q')) =
        a • (if h' : p = r then _ else (0 : D.obj p q'))
      simp [h]

@[simp]
lemma singleTot_self {P Q : ℕ} (D : BoundedDoubleComplex R P Q) {m : ℕ} (r q : ℕ)
    (hrq : r + q = m) (z : D.obj r q) :
    D.singleTot r q hrq z (totIdx r q hrq) = z := by
  change (if h : r = r then cast rfl z else 0) = z
  simp

lemma singleTot_ne {P Q : ℕ} (D : BoundedDoubleComplex R P Q) {m : ℕ} (r q : ℕ)
    (hrq : r + q = m) (p q' : ℕ) (hpq : p + q' = m) (hne : p ≠ r) (z : D.obj r q) :
    D.singleTot r q hrq z (totIdx p q' hpq) = 0 := by
  change (if h : p = r then _ else (0 : D.obj p q')) = 0
  simp [hne]

/-- A morphism of total complexes `Ψ : D₁.tot ⟶ D₂.tot` is lower-triangular (preserves the
column filtration) if whenever `x` vanishes in columns `< p₀`, so does `Ψ.f m x`. -/
@[expose] def IsLowerTriangular {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (Ψ : BoundedComplex.Hom D₁.tot D₂.tot) : Prop :=
  ∀ (m p₀ : ℕ) (x : D₁.tot.obj m),
    (∀ (p q : ℕ) (hpq : p + q = m), p < p₀ → x (totIdx p q hpq) = 0) →
    ∀ (p q : ℕ) (hpq : p + q = m), p < p₀ → Ψ.f m x (totIdx p q hpq) = 0

/-- The `r`-th diagonal column morphism `D₁.colComplex r ⟶ D₂.colComplex r` induced by a
lower-triangular morphism `Ψ : D₁.tot ⟶ D₂.tot`. -/
def diagColMap {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (Ψ : BoundedComplex.Hom D₁.tot D₂.tot)
    (hΨ : IsLowerTriangular Ψ) (r : ℕ) :
    BoundedComplex.Hom (D₁.colComplex r) (D₂.colComplex r) where
  f q :=
    { toFun := fun z ↦ Ψ.f (r + q) (D₁.singleTot r q rfl z) (totIdx r q rfl)
      map_add' := fun z₁ z₂ ↦ by
        let a₁ : D₁.obj r q := z₁
        let a₂ : D₁.obj r q := z₂
        change Ψ.f (r + q) (D₁.singleTot r q rfl (a₁ + a₂)) (totIdx r q rfl) =
          Ψ.f (r + q) (D₁.singleTot r q rfl a₁) (totIdx r q rfl) +
            Ψ.f (r + q) (D₁.singleTot r q rfl a₂) (totIdx r q rfl)
        rw [map_add, map_add]
        rfl
      map_smul' := fun a z ↦ by
        let z' : D₁.obj r q := z
        change Ψ.f (r + q) (D₁.singleTot r q rfl (a • z')) (totIdx r q rfl) =
          a • Ψ.f (r + q) (D₁.singleTot r q rfl z') (totIdx r q rfl)
        rw [map_smul, map_smul]
        rfl }
  comm q z := by
    let z' : D₁.obj r q := z
    let x : D₁.tot.obj (r + q) := D₁.singleTot r q rfl z'
    let x' : ∀ pq : TotIdx (r + q), D₁.obj pq.1.1.1 pq.1.2.1 := x
    let y : D₂.tot.obj (r + q) := Ψ.f (r + q) x
    let y' : ∀ pq : TotIdx (r + q), D₂.obj pq.1.1.1 pq.1.2.1 := y
    have hx_lt : ∀ (p q' : ℕ) (hpq : p + q' = r + q), p < r → x' (totIdx p q' hpq) = 0 :=
      fun p q' hpq hlt ↦ D₁.singleTot_ne r q rfl p q' hpq (by omega) z'
    have hy_lt : ∀ (p q' : ℕ) (hpq : p + q' = r + q), p < r → y' (totIdx p q' hpq) = 0 :=
      hΨ (r + q) r x hx_lt
    have hHy : totDiffH D₂ (r + q) y' (totIdx r (q + 1) rfl) = 0 := by
      cases r with
      | zero => exact totDiffH_zero D₂ _ y' _ _
      | succ r' =>
        rw [totDiffH_succ, hy_lt r' (q + 1) (by omega) (Nat.lt_succ_self r'), map_zero]
    have hd2y : D₂.tot.d (r + q) y (totIdx r (q + 1) rfl) =
        (-1 : ℤ) ^ r • D₂.dv r q (y' (totIdx r q rfl)) := by
      change totDiffH D₂ (r + q) y' (totIdx r (q + 1) rfl) +
          totDiffV D₂ (r + q) y' (totIdx r (q + 1) rfl) = _
      rw [hHy, zero_add, totDiffV_succ]
    let w : D₁.tot.obj (r + q + 1) :=
      D₁.tot.d (r + q) x - (-1 : ℤ) ^ r • D₁.singleTot r (q + 1) rfl (D₁.dv r q z')
    have hw_lt : ∀ (p q' : ℕ) (hpq : p + q' = r + q + 1), p < r + 1 →
        w (totIdx p q' hpq) = 0 := by
      intro p q' hpq hlt
      change totDiffH D₁ (r + q) x' (totIdx p q' hpq) +
          totDiffV D₁ (r + q) x' (totIdx p q' hpq) -
          (-1 : ℤ) ^ r • D₁.singleTot r (q + 1) rfl (D₁.dv r q z') (totIdx p q' hpq) = 0
      by_cases hpr : p = r
      · subst hpr
        have hq' : q' = q + 1 := by omega
        subst hq'
        have hHx : totDiffH D₁ (p + q) x' (totIdx p (q + 1) rfl) = 0 := by
          cases p with
          | zero => exact totDiffH_zero D₁ _ x' _ _
          | succ p' =>
            rw [totDiffH_succ, hx_lt p' (q + 1) (by omega) (Nat.lt_succ_self p'), map_zero]
        rw [hHx, zero_add, totDiffV_succ]
        change (-1 : ℤ) ^ p • D₁.dv p q (D₁.singleTot p q rfl z' (totIdx p q rfl)) -
            (-1 : ℤ) ^ p • D₁.singleTot p (q + 1) rfl (D₁.dv p q z') (totIdx p (q + 1) rfl) = 0
        rw [singleTot_self, singleTot_self, sub_self]
      · have hplt : p < r := by omega
        have hHx : totDiffH D₁ (r + q) x' (totIdx p q' hpq) = 0 := by
          cases p with
          | zero => exact totDiffH_zero D₁ _ x' _ _
          | succ p' =>
            rw [totDiffH_succ, hx_lt p' q' (by omega) (by omega), map_zero]
        have hVx : totDiffV D₁ (r + q) x' (totIdx p q' hpq) = 0 := by
          cases q' with
          | zero => exact totDiffV_zero D₁ _ x' _ _
          | succ q'' =>
            rw [totDiffV_succ, hx_lt p q'' (by omega) hplt, map_zero, smul_zero]
        rw [hHx, hVx, add_zero, singleTot_ne D₁ r (q + 1) rfl p q' hpq hpr, smul_zero, sub_zero]
    have hw0 : Ψ.f (r + q + 1) w (totIdx r (q + 1) rfl) = 0 :=
      hΨ (r + q + 1) (r + 1) w hw_lt r (q + 1) rfl (Nat.lt_succ_self r)
    have heq : (-1 : ℤ) ^ r • D₂.dv r q (y' (totIdx r q rfl)) =
        (-1 : ℤ) ^ r • Ψ.f (r + q + 1) (D₁.singleTot r (q + 1) rfl (D₁.dv r q z'))
          (totIdx r (q + 1) rfl) := by
      have hsub := hw0
      dsimp only [w] at hsub
      rw [map_sub, map_zsmul] at hsub
      have hsub' : Ψ.f (r + q + 1) (D₁.tot.d (r + q) x) (totIdx r (q + 1) rfl) -
          (-1 : ℤ) ^ r • Ψ.f (r + q + 1) (D₁.singleTot r (q + 1) rfl (D₁.dv r q z'))
            (totIdx r (q + 1) rfl) = 0 := hsub
      rw [← hd2y, Ψ.comm (r + q) x]
      exact sub_eq_zero.mp hsub'
    have hmul := congrArg ((-1 : ℤ) ^ r • ·) heq
    rw [smul_smul, smul_smul, ← sq, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow,
      one_zsmul, one_zsmul] at hmul
    exact hmul

@[simp]
lemma diagColMap_f {P₁ Q₁ P₂ Q₂ : ℕ} {D₁ : BoundedDoubleComplex R P₁ Q₁}
    {D₂ : BoundedDoubleComplex R P₂ Q₂} (Ψ : BoundedComplex.Hom D₁.tot D₂.tot)
    (hΨ : IsLowerTriangular Ψ) (r q : ℕ) (z : D₁.obj r q) :
    (diagColMap Ψ hΨ r).f q z = Ψ.f (r + q) (D₁.singleTot r q rfl z) (totIdx r q rfl) := by rfl

/-- **Lower-triangular total-complex quasi-isomorphism theorem**: a morphism
`Ψ : D₁.tot ⟶ D₂.tot` that preserves the column filtration and induces a quasi-isomorphism on
every diagonal column `diagColMap Ψ hΨ r` is a quasi-isomorphism. -/
theorem isQuasiIso_of_lowerTriangular :
    ∀ {P Q : ℕ} {D₁ D₂ : BoundedDoubleComplex R P Q}
      (Ψ : BoundedComplex.Hom D₁.tot D₂.tot) (hΨ : IsLowerTriangular Ψ),
      (∀ r, BoundedComplex.IsQuasiIso (diagColMap Ψ hΨ r)) →
      BoundedComplex.IsQuasiIso Ψ := by
  intro P
  induction P with
  | zero =>
    intro Q D₁ D₂ Ψ _ _ m
    have _ : ∀ pq : TotIdx m, Subsingleton (D₁.obj pq.1.1.1 pq.1.2.1) :=
      fun pq ↦ D₁.vanish_h pq.1.1.1 pq.1.2.1 (Nat.zero_le _)
    have _ : ∀ pq : TotIdx m, Subsingleton (D₂.obj pq.1.1.1 pq.1.2.1) :=
      fun pq ↦ D₂.vanish_h pq.1.1.1 pq.1.2.1 (Nat.zero_le _)
    have _ : Subsingleton (D₁.tot.obj m) :=
      inferInstanceAs (Subsingleton (∀ pq : TotIdx m, D₁.obj pq.1.1.1 pq.1.2.1))
    have _ : Subsingleton (D₂.tot.obj m) :=
      inferInstanceAs (Subsingleton (∀ pq : TotIdx m, D₂.obj pq.1.1.1 pq.1.2.1))
    have _ : Subsingleton (D₁.tot.cohom m) := inferInstance
    have _ : Subsingleton (D₂.tot.cohom m) := inferInstance
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ P ih =>
    intro Q D₁ D₂ Ψ hΨ hcol
    let Ψsf : ∀ m, D₁.shiftH.tot.obj m →ₗ[R] D₂.shiftH.tot.obj m := fun m ↦
      { toFun := fun y pq ↦
          Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y)
            (totIdx (pq.1.1.1 + 1) pq.1.2.1 (by have := pq.2; omega))
        map_add' := fun y₁ y₂ ↦ by
          funext pq
          let a₁ : D₁.shiftH.tot.shift1.obj (m + 1) := y₁
          let a₂ : D₁.shiftH.tot.shift1.obj (m + 1) := y₂
          change Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) (a₁ + a₂)) _ =
            Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) a₁) _ +
              Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) a₂) _
          rw [map_add, map_add]; rfl
        map_smul' := fun a y ↦ by
          funext pq
          let y' : D₁.shiftH.tot.shift1.obj (m + 1) := y
          change Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) (a • y')) _ =
            a • Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y') _
          rw [map_smul, map_smul]; rfl }
    have hsq1_succ : ∀ m (y : D₁.shiftH.tot.obj m),
        Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y) = D₂.shiftHIncl.f (m + 1) (Ψsf m y) := by
      intro m y
      let y' : ∀ pq : TotIdx m, D₁.obj (pq.1.1.1 + 1) pq.1.2.1 := y
      let z' : ∀ pq : TotIdx m, D₂.obj (pq.1.1.1 + 1) pq.1.2.1 := Ψsf m y
      apply tot_funext
      intro p q hpq
      cases p with
      | zero =>
        change Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y) (totIdx 0 q hpq) =
          shiftHInclFun D₂ m z' (totIdx 0 q hpq)
        rw [shiftHInclFun_zero]
        refine hΨ (m + 1) 1 (D₁.shiftHIncl.f (m + 1) y) (fun p' q' hpq' hlt ↦ ?_) 0 q hpq
          Nat.zero_lt_one
        have hp' : p' = 0 := by omega
        subst hp'
        exact shiftHInclFun_zero D₁ m y' q' hpq'
      | succ p' =>
        change Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y) (totIdx (p' + 1) q hpq) =
          shiftHInclFun D₂ m z' (totIdx (p' + 1) q hpq)
        rw [shiftHInclFun_succ]
        rfl
    obtain ⟨hf₁, hg₁, hex₁⟩ := shiftH_shortExact D₁
    obtain ⟨hf₂, hg₂, hex₂⟩ := shiftH_shortExact D₂
    let Ψs : BoundedComplex.Hom D₁.shiftH.tot D₂.shiftH.tot :=
      { f := Ψsf
        comm := fun m y ↦ by
          apply hf₂ (m + 2)
          let y1 : D₁.shiftH.tot.shift1.obj (m + 1) := y
          let y2 : D₂.shiftH.tot.shift1.obj (m + 1) := Ψsf m y
          change D₂.shiftHIncl.f (m + 2) (D₂.shiftH.tot.shift1.d (m + 1) y2) =
            D₂.shiftHIncl.f (m + 2) (Ψsf (m + 1) (D₁.shiftH.tot.d m y))
          rw [← D₂.shiftHIncl.comm (m + 1) y2, ← hsq1_succ m y, Ψ.comm (m + 1),
            ← hsq1_succ (m + 1) (D₁.shiftH.tot.d m y)]
          exact congrArg (Ψ.f (m + 2)) (D₁.shiftHIncl.comm (m + 1) y1) }
    have hΨs : IsLowerTriangular Ψs := by
      intro m p₀ y hy p q hpq hlt
      let y' : ∀ pq : TotIdx m, D₁.obj (pq.1.1.1 + 1) pq.1.2.1 := y
      change Ψ.f (m + 1) (D₁.shiftHIncl.f (m + 1) y) (totIdx (p + 1) q (by omega)) = 0
      refine hΨ (m + 1) (p₀ + 1) (D₁.shiftHIncl.f (m + 1) y) (fun p' q' hpq' hlt' ↦ ?_)
        (p + 1) q (by omega) (Nat.succ_lt_succ hlt)
      cases p' with
      | zero => exact shiftHInclFun_zero D₁ m y' q' hpq'
      | succ p'' =>
        change shiftHInclFun D₁ m y' (totIdx (p'' + 1) q' hpq') = 0
        rw [shiftHInclFun_succ]
        exact hy p'' q' (by omega) (by omega)
    have hcast : ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (r q : ℕ) (h₁ : r + q = m₁) (h₂ : r + q = m₂)
        (z : D₁.obj r q),
        Ψ.f m₁ (D₁.singleTot r q h₁ z) (totIdx r q h₁) =
          Ψ.f m₂ (D₁.singleTot r q h₂ z) (totIdx r q h₂) := by
      rintro m _ rfl _ _ _ _ _; rfl
    have hsingle_incl : ∀ (r q : ℕ) (z : D₁.shiftH.obj r q),
        D₁.shiftHIncl.f (r + q + 1) (D₁.shiftH.singleTot r q rfl z) =
          D₁.singleTot (r + 1) q (by omega) z := by
      intro r q z
      let z' : D₁.obj (r + 1) q := z
      let s : ∀ pq : TotIdx (r + q), D₁.obj (pq.1.1.1 + 1) pq.1.2.1 :=
        D₁.shiftH.singleTot r q rfl z
      apply tot_funext
      intro p q' hpq
      cases p with
      | zero =>
        change shiftHInclFun D₁ (r + q) s (totIdx 0 q' hpq) =
          D₁.singleTot (r + 1) q (by omega) z' (totIdx 0 q' hpq)
        rw [shiftHInclFun_zero, singleTot_ne D₁ (r + 1) q (by omega) 0 q' hpq (by omega)]
      | succ p' =>
        change shiftHInclFun D₁ (r + q) s (totIdx (p' + 1) q' hpq) =
          D₁.singleTot (r + 1) q (by omega) z' (totIdx (p' + 1) q' hpq)
        rw [shiftHInclFun_succ]
        by_cases hpr : p' = r
        · subst hpr
          have hq' : q' = q := by omega
          subst hq'
          exact (singleTot_self D₁.shiftH p' q' rfl z).trans
            (singleTot_self D₁ (p' + 1) q' (by omega) z').symm
        · exact (singleTot_ne D₁.shiftH r q rfl p' q' (by omega) hpr z).trans
            (singleTot_ne D₁ (r + 1) q (by omega) (p' + 1) q' hpq (by omega) z').symm
    have hshift_qiso : BoundedComplex.IsQuasiIso Ψs.shift1 := by
      rw [BoundedComplex.isQuasiIso_shift1_iff]
      refine ih Ψs hΨs fun r q ↦ ?_
      have hcomm (x : (D₁.shiftH.colComplex r).cohom q) :
          shiftHColEquiv D₂ r q (BoundedComplex.cohomMap (diagColMap Ψs hΨs r) q x) =
            BoundedComplex.cohomMap (diagColMap Ψ hΨ (r + 1)) q (shiftHColEquiv D₁ r q x) := by
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        change Ψ.f (r + q + 1) (D₁.shiftHIncl.f (r + q + 1) (D₁.shiftH.singleTot r q rfl y))
            (totIdx (r + 1) q (by omega)) =
          Ψ.f ((r + 1) + q) (D₁.singleTot (r + 1) q rfl y) (totIdx (r + 1) q rfl)
        rw [hsingle_incl r q y]
        exact hcast (by omega) (r + 1) q (by omega) rfl y
      have heq : BoundedComplex.cohomMap (diagColMap Ψs hΨs r) q =
          (shiftHColEquiv D₂ r q).symm.toLinearMap.comp
            ((BoundedComplex.cohomMap (diagColMap Ψ hΨ (r + 1)) q).comp
              (shiftHColEquiv D₁ r q).toLinearMap) := by
        apply LinearMap.ext
        intro x
        apply (shiftHColEquiv D₂ r q).injective
        rw [hcomm]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      rw [heq]
      exact (shiftHColEquiv D₂ r q).symm.bijective.comp
        ((hcol (r + 1) q).comp (shiftHColEquiv D₁ r q).bijective)
    have hsq1 : ∀ m x, Ψ.f m (D₁.shiftHIncl.f m x) =
        D₂.shiftHIncl.f m (Ψs.shift1.f m x) := by
      intro m x
      cases m with
      | zero => simp [shiftHIncl]
      | succ m => exact hsq1_succ m x
    have hsq2 : ∀ m x, (diagColMap Ψ hΨ 0).f m (D₁.colZeroProj.f m x) =
        D₂.colZeroProj.f m (Ψ.f m x) := by
      intro m x
      let u : D₁.tot.obj m :=
        x - D₁.singleTot 0 m (Nat.zero_add m) (x (totIdx 0 m (Nat.zero_add m)))
      have hu : ∀ (p q : ℕ) (hpq : p + q = m), p < 1 → u (totIdx p q hpq) = 0 := by
        intro p q hpq hlt
        have hp0 : p = 0 := by omega
        subst hp0
        have hqm : q = m := by omega
        subst hqm
        change x (totIdx 0 q (Nat.zero_add q)) -
          D₁.singleTot 0 q (Nat.zero_add q) (x (totIdx 0 q (Nat.zero_add q)))
            (totIdx 0 q (Nat.zero_add q)) = 0
        rw [singleTot_self, sub_self]
      have h0 : Ψ.f m u (totIdx 0 m (Nat.zero_add m)) = 0 :=
        hΨ m 1 u hu 0 m (Nat.zero_add m) Nat.zero_lt_one
      have hsub : Ψ.f m (x - D₁.singleTot 0 m (Nat.zero_add m)
          (x (totIdx 0 m (Nat.zero_add m)))) (totIdx 0 m (Nat.zero_add m)) = 0 := h0
      rw [map_sub] at hsub
      have hsub' : Ψ.f m x (totIdx 0 m (Nat.zero_add m)) -
          Ψ.f m (D₁.singleTot 0 m (Nat.zero_add m) (x (totIdx 0 m (Nat.zero_add m))))
            (totIdx 0 m (Nat.zero_add m)) = 0 := hsub
      exact (hcast (Nat.zero_add m) 0 m rfl (Nat.zero_add m) _).trans
        (sub_eq_zero.mp hsub').symm
    have hcomp1 : Ψ.comp D₁.shiftHIncl = D₂.shiftHIncl.comp Ψs.shift1 :=
      boundedHom_ext hsq1
    have hcomp2 : (diagColMap Ψ hΨ 0).comp D₁.colZeroProj = D₂.colZeroProj.comp Ψ :=
      boundedHom_ext hsq2
    intro m
    cases m with
    | zero =>
      have _ : Subsingleton (D₁.shiftH.tot.shift1.cohom 0) :=
        BoundedComplex.subsingleton_cohom_shift1_zero _
      have _ : Subsingleton (D₂.shiftH.tot.shift1.cohom 0) :=
        BoundedComplex.subsingleton_cohom_shift1_zero _
      exact BoundedComplex.five_lemma
        (a₁ := (0 : PUnit →ₗ[R] D₁.shiftH.tot.shift1.cohom 0))
        (a₂ := BoundedComplex.cohomMap D₁.shiftHIncl 0)
        (a₃ := BoundedComplex.cohomMap D₁.colZeroProj 0)
        (a₄ := BoundedComplex.connectHom hf₁ hg₁ hex₁ 0)
        (b₁ := (0 : PUnit →ₗ[R] D₂.shiftH.tot.shift1.cohom 0))
        (b₂ := BoundedComplex.cohomMap D₂.shiftHIncl 0)
        (b₃ := BoundedComplex.cohomMap D₂.colZeroProj 0)
        (b₄ := BoundedComplex.connectHom hf₂ hg₂ hex₂ 0)
        (f₁ := LinearMap.id)
        (f₂ := BoundedComplex.cohomMap Ψs.shift1 0)
        (f₃ := BoundedComplex.cohomMap Ψ 0)
        (f₄ := BoundedComplex.cohomMap (diagColMap Ψ hΨ 0) 0)
        (f₅ := BoundedComplex.cohomMap Ψs.shift1 1)
        (fun _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩,
          fun ⟨_, hx⟩ ↦ by rw [← hx, LinearMap.zero_apply, map_zero]⟩)
        (BoundedComplex.exact_cohomMap_cohomMap hf₁ hg₁ hex₁ 0)
        (BoundedComplex.exact_cohomMap_connectHom hf₁ hg₁ hex₁ 0)
        (fun _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩,
          fun ⟨_, hx⟩ ↦ by rw [← hx, LinearMap.zero_apply, map_zero]⟩)
        (BoundedComplex.exact_cohomMap_cohomMap hf₂ hg₂ hex₂ 0)
        (BoundedComplex.exact_cohomMap_connectHom hf₂ hg₂ hex₂ 0)
        (fun _ ↦ Subsingleton.elim _ _)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ 0) hcomp1) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ 0) hcomp2) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            Ψs.shift1 Ψ (diagColMap Ψ hΨ 0) hsq1 hsq2 0) x)
        (fun y ↦ ⟨y, rfl⟩) (hshift_qiso 0) (hcol 0 0) (hshift_qiso 1).1
    | succ m =>
      exact BoundedComplex.five_lemma
        (a₁ := BoundedComplex.connectHom hf₁ hg₁ hex₁ m)
        (a₂ := BoundedComplex.cohomMap D₁.shiftHIncl (m + 1))
        (a₃ := BoundedComplex.cohomMap D₁.colZeroProj (m + 1))
        (a₄ := BoundedComplex.connectHom hf₁ hg₁ hex₁ (m + 1))
        (b₁ := BoundedComplex.connectHom hf₂ hg₂ hex₂ m)
        (b₂ := BoundedComplex.cohomMap D₂.shiftHIncl (m + 1))
        (b₃ := BoundedComplex.cohomMap D₂.colZeroProj (m + 1))
        (b₄ := BoundedComplex.connectHom hf₂ hg₂ hex₂ (m + 1))
        (f₁ := BoundedComplex.cohomMap (diagColMap Ψ hΨ 0) m)
        (f₂ := BoundedComplex.cohomMap Ψs.shift1 (m + 1))
        (f₃ := BoundedComplex.cohomMap Ψ (m + 1))
        (f₄ := BoundedComplex.cohomMap (diagColMap Ψ hΨ 0) (m + 1))
        (f₅ := BoundedComplex.cohomMap Ψs.shift1 (m + 2))
        (BoundedComplex.exact_connectHom_cohomMap hf₁ hg₁ hex₁ m)
        (BoundedComplex.exact_cohomMap_cohomMap hf₁ hg₁ hex₁ (m + 1))
        (BoundedComplex.exact_cohomMap_connectHom hf₁ hg₁ hex₁ (m + 1))
        (BoundedComplex.exact_connectHom_cohomMap hf₂ hg₂ hex₂ m)
        (BoundedComplex.exact_cohomMap_cohomMap hf₂ hg₂ hex₂ (m + 1))
        (BoundedComplex.exact_cohomMap_connectHom hf₂ hg₂ hex₂ (m + 1))
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            Ψs.shift1 Ψ (diagColMap Ψ hΨ 0) hsq1 hsq2 m) x)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ (m + 1)) hcomp1) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ by
          have h := LinearMap.congr_fun
            (congrArg (fun ψ ↦ BoundedComplex.cohomMap ψ (m + 1)) hcomp2) x
          simpa only [BoundedComplex.cohomMap_comp, LinearMap.comp_apply] using h)
        (fun x ↦ LinearMap.congr_fun
          (BoundedComplex.connectHom_naturality hf₁ hg₁ hex₁ hf₂ hg₂ hex₂
            Ψs.shift1 Ψ (diagColMap Ψ hΨ 0) hsq1 hsq2 (m + 1)) x)
        (hcol 0 m).2 (hshift_qiso (m + 1)) (hcol 0 (m + 1)) (hshift_qiso (m + 2)).1

end BoundedDoubleComplex

end AlgebraicGeometry
